/-
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Contracts.Spec.Framework
public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Net
open LeanVirtio LeanVirtio.Transport

/-! ## Modern virtio-net wire format (§5.1.9)

One queue pair, no checksum or segmentation offload, no mergeable RX buffers.
The 12-byte header includes num_buffers even without MRG_RXBUF. Ethernet
frames are opaque here. This profile accepts lengths from a bare 14-byte
header to 1514 bytes excluding the FCS. -/

abbrev Frame := List UInt8

def FrameOK (p : Frame) : Prop := 14 ≤ p.length ∧ p.length ≤ 1514

def frameCheck (p : Frame) : Bool := decide (14 ≤ p.length) && decide (p.length ≤ 1514)

def txBytes (p : Frame) : List UInt8 := [0,0,0,0,0,0,0,0,0,0,0,0] ++ p
def rxBytes (p : Frame) : List UInt8 := [0,0,0,0,0,0,0,0,0,0,1,0] ++ p

/-- The high byte of num_buffers is zero in both directions. Bytes 2–9
are unused in this profile and are never consulted by the decoder. -/
def decodeFrame (count : UInt8) (bs : List UInt8) : Option Frame :=
  let p := bs.drop 12
  if bs[0]? == some 0 && bs[1]? == some 0 && bs[10]? == some count &&
      bs[11]? == some 0 && frameCheck p then some p else none

def decodeTx (bs : List UInt8) : Option Frame := decodeFrame 0 bs
def decodeRx (bs : List UInt8) : Option Frame := decodeFrame 1 bs

def TxValid (bs : List UInt8) : Prop :=
  bs[0]? = some 0 ∧ bs[1]? = some 0 ∧ bs[10]? = some 0 ∧ bs[11]? = some 0 ∧
    FrameOK (bs.drop 12)

def RxValid (bs : List UInt8) : Prop :=
  bs[0]? = some 0 ∧ bs[1]? = some 0 ∧ bs[10]? = some 1 ∧ bs[11]? = some 0 ∧
    FrameOK (bs.drop 12)

/-! ## Modern network device, one queue pair and no optional features -/

def profile : DeviceProfile where
  deviceId := 1
  minQueues := 2
  maxQueues := some 2

inductive Op where
  | rx | tx
  deriving DecidableEq, Repr

/-- Pending ingress and a log of frames handed to the transmit backend.
The latter is local acceptance, with no guarantee about a remote peer. -/
structure State where
  rx : List Frame
  tx : List Frame
  deriving DecidableEq, Repr

def initial : State := ⟨[], []⟩

def Inv (s : State) : Prop :=
  (∀ p ∈ s.rx, FrameOK p) ∧ (∀ p ∈ s.tx, FrameOK p)

def arrive (s : State) (p : Frame) : State :=
  if frameCheck p then { s with rx := s.rx ++ [p] } else s

def HostStep (s t : State) : Prop := ∃ p, t = arrive s p

def MayStart (s : State) (q : Nat) : Prop := q = 0 → s.rx ≠ []

def canStart (s : State) (q : Nat) : Bool := q != 0 || !s.rx.isEmpty

/-- RX posts a single buffer, possibly scattered across disjoint writable
regions. The aggregate capacity must accommodate the smallest frame.
The 1526-byte recommendation is a separate, sufficient size for all frames. -/
def Valid (r : ChainRequest) : Prop :=
  if r.qIdx = 0 then r.readable = [] ∧ r.writable.Pairwise GuestRange.disjoint ∧ 26 ≤ r.capacity
  else r.qIdx = 1 ∧ r.writable = [] ∧ TxValid r.input

def Recommended (r : ChainRequest) : Prop := r.qIdx = 0 → 1526 ≤ r.capacity

/-- A packet can exist and still be too large for a particular request.
Only the queue-level check MayStart is performed before popping a chain. -/
def Ready (s : State) (r : ChainRequest) : Prop :=
  r.qIdx = 0 → ∃ p tail, s.rx = p :: tail ∧ 12 + p.length ≤ r.capacity

def checkRequest (r : ChainRequest) : Bool :=
  if r.qIdx = 0 then r.readable.isEmpty && pairwiseDisjointBool r.writable && decide (26 ≤ r.capacity)
  else r.qIdx == 1 && r.writable.isEmpty && (decodeTx r.input).isSome

/-- No completion is permitted for an empty receive queue. For nonempty
queues, payload identity is required but irrelevant header bytes are free. -/
def Reply (s : State) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  if r.qIdx = 0 then
    r.readable = [] ∧ n = bs.length ∧ n ≤ r.capacity ∧ n < U32_MOD ∧
      RxValid bs ∧ s.rx.head? = some (bs.drop 12)
  else r.qIdx = 1 ∧ r.writable = [] ∧ bs = [] ∧ n = 0

def checkResponse (s : State) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Bool :=
  if r.qIdx = 0 then
    r.readable.isEmpty && n == bs.length && decide (n ≤ r.capacity) && decide (n < U32_MOD) &&
      (decodeRx bs).isSome && s.rx.head? == decodeRx bs
  else r.qIdx == 1 && r.writable.isEmpty && bs.isEmpty && n == 0

/-- Invalid TX headers are consumed and dropped without backend submission. -/
def Next (s : State) (r : ChainRequest) (bs : List UInt8) (_n : Nat) (t : State) : Prop :=
  if r.qIdx = 0 then s.rx = bs.drop 12 :: t.rx ∧ t.tx = s.tx
  else (TxValid r.input → t.rx = s.rx ∧ t.tx = s.tx ++ [r.input.drop 12]) ∧
       (¬ TxValid r.input → t = s)

def Fault (s : State) (r : ChainRequest) : DeviceFaultReason → Prop
  | .unexpectedQueue q => q = r.qIdx ∧ q ≠ 0 ∧ q ≠ 1
  | .forbiddenReadableBuffers n =>
      r.qIdx = 0 ∧ r.readable ≠ [] ∧ n = r.input.length
  | .forbiddenWritableBuffers n =>
      r.qIdx = 1 ∧ r.writable ≠ [] ∧ n = r.capacity
  | .responseExceedsWritableCapacity n k =>
      r.qIdx = 0 ∧ r.readable = [] ∧ k = r.capacity ∧
      ∃ p tail, s.rx = p :: tail ∧ n = 12 + p.length ∧ k < n
  | _ => False

def Accept (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  r.observed (writeConsumerStream r.mem r.writable bs) n = bs ∧
    if r.qIdx = 0 then n = bs.length ∧ decodeRx bs = some (bs.drop 12)
    else n = 0 ∧ bs = []

def Effect (op : Op) (s t : State) (n : Nat) (seen : List UInt8) : Prop :=
  match op with
  | .rx => ∃ p, s.rx = p :: t.rx ∧ decodeRx seen = some p ∧ n = 12 + p.length
  | .tx => n = 0 ∧ seen = [] ∧ ∃ p, FrameOK p ∧ t.tx = s.tx ++ [p]

def contract : DeviceContract State where
  profile := profile
  Op := Op
  IsOp := fun op r => r.qIdx = match op with | .rx => 0 | .tx => 1
  Effect := Effect
  Inv := Inv
  DriverValid := fun _ => Valid
  MayStart := MayStart
  Ready := Ready
  ResponseValid := Reply
  Next := Next
  FaultAllowed := fun s r why t => t = s ∧ Fault s r why
  DriverAccept := Accept
  ResetPost := fun _ t => t = initial
  QueueResetPost := fun _ s t => t = s
  FeaturesPost := fun _ s t => t = s

/-- Raw callback for admitted chains. The empty-RX branch is a totalization
for the upstream two-result API. Use model.poll or the guarded bridges.
The common laws exclude this branch from all admitted RX executions. -/
def handle (s : State) (q : Nat) (input : List UInt8) (hasR hasW : Bool)
    (cap : Nat) : DeviceChainResult State :=
  if q = 0 then
    if hasR then .fault s (.forbiddenReadableBuffers input.length)
    else match s.rx with
      | [] => .complete s []
      | p :: rest => .complete { s with rx := rest } (rxBytes p)
  else if q = 1 then
    if hasW then .fault s (.forbiddenWritableBuffers cap)
    else match decodeTx input with
      | none => .complete s []
      | some p => .complete { s with tx := s.tx ++ [p] } []
  else .fault s (.unexpectedQueue q)

def protocol : DeviceProtocol State where
  profile := profile
  initState := initial
  onReset := fun _ => initial
  onQueueReset := fun _ s => s
  handleChain := handle

def model : DeviceModel State where
  protocol := protocol
  HostStep := HostStep
  canStart := canStart
  checkRequest := fun _ => checkRequest
  checkResponse := checkResponse

end LeanVirtio.Device.Net
end
