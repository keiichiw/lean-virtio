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

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Block
open LeanVirtio LeanVirtio.Transport

/-- Modern virtio-blk request header (§5.2.6). This profile sets the middle word to zero. -/
def encodeHeader (kind : UInt32) (sector : UInt64) : List UInt8 :=
  LeanVirtio.encodeU32LE kind.toNat ++ [0, 0, 0, 0] ++ LeanVirtio.encodeU64LE sector.toNat

/-- The middle word carries no negotiated field in this profile. Retain the complete body. -/
def decodeHeader : List UInt8 → Option (UInt32 × UInt64 × List UInt8)
  | k0 :: k1 :: k2 :: k3 :: _ :: _ :: _ :: _ ::
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: body =>
    some (UInt32.ofNat (LeanVirtio.decodeU32LE k0 k1 k2 k3),
          UInt64.ofNat (LeanVirtio.decodeU64LE s0 s1 s2 s3 s4 s5 s6 s7), body)
  | _ => none

/-- Byte-addressed storage. The request validator enforces the sector capacity. -/
abbrev Disk := Nat → UInt8

def readBytes (d : Disk) (offset n : Nat) : List UInt8 :=
  (List.range n).map fun i => d (offset + i)

def writeBytes (d : Disk) (offset : Nat) (bs : List UInt8) : Disk :=
  fun a => if a < offset then d a else bs[a - offset]?.getD (d a)

/-! ## Modern, single-queue block profile (§5.2)
The offered device-specific bit is FLUSH. There is no CONFIG_WCE, RO or MQ.
The fixed capacity is measured in 512-byte sectors. All offset arithmetic after
decoding is on Nat so the capacity check cannot wrap. -/

def profile : DeviceProfile where
  deviceId := 2
  minQueues := 1
  maxQueues := some 1
  definedDeviceFeatures := featureBit 9
  hasConfigSpace := true
  minConfigSpaceSize := 8

structure State where
  live : Disk
  stable : Disk
  flush : Bool
  online : Bool

def initial : State := ⟨fun _ => 0, fun _ => 0, false, true⟩

/-- Writethrough makes the live and persistent images coincide. -/
def Inv (s : State) : Prop := s.flush = false → s.stable = s.live

/-- The reference backend drains its cache at reset and when reconfiguring.
Power loss is a separate host event. Reset is not a portable flush primitive. -/
def configure (s : State) (enabled : Bool) : State :=
  { s with stable := s.live, flush := enabled }

def crash (s : State) : State := { s with live := s.stable, online := false }

inductive HostStep : State → State → Prop where
  | availability (s : State) (b : Bool) : HostStep s { s with online := b }
  | powerLoss (s : State) : HostStep s (crash s)

inductive Op where
  | read | write | flush | getId
  deriving DecidableEq, Repr

inductive Cmd where
  | read (sector : UInt64)
  | write (sector : UInt64) (body : List UInt8)
  | flush
  | getId
  | malformed
  | unsupported
  deriving DecidableEq, Repr

/-- This profile requires the recommended empty FLUSH data field.
A nonzero FLUSH sector violates the separate mandatory driver condition. -/
def parse (input : List UInt8) : Cmd :=
  match decodeHeader input with
  | none => .malformed
  | some (kind, sector, body) =>
    if kind = 0 then if body.isEmpty then .read sector else .malformed
    else if kind = 1 then .write sector body
    else if kind = 4 then if sector = 0 ∧ body = [] then .flush else .malformed
    else if kind = 8 then if sector = 0 ∧ body = [] then .getId else .malformed
    else .unsupported

/-- A zero-byte transfer is aligned and may start at end of disk. -/
def Fits (sectors sector : UInt64) (n : Nat) : Prop :=
  n % 512 = 0 ∧ sector.toNat + n / 512 ≤ sectors.toNat

def Layout (sectors : UInt64) (cap : Nat) : Cmd → Prop
  | .read a => 0 < cap ∧ Fits sectors a (cap - 1)
  | .write a body => cap = 1 ∧ Fits sectors a body.length
  | .flush => cap = 1
  | .getId => cap = 21
  | .malformed | .unsupported => False

def Supports (s : State) : Cmd → Prop
  | .unsupported => False
  | .flush => s.flush = true
  | _ => True

/-- A status slot must exist and the whole reply must fit in used.len. -/
def Channel (r : ChainRequest) : Prop :=
  r.qIdx = 0 ∧ 0 < r.capacity ∧ r.capacity < U32_MOD

def Valid (sectors : UInt64) (s : State) (r : ChainRequest) : Prop :=
  Channel r ∧ Supports s (parse r.input) ∧ Layout sectors r.capacity (parse r.input)

def fitsCheck (sectors sector : UInt64) (n : Nat) : Bool :=
  n % 512 == 0 && decide (sector.toNat * 512 + n ≤ sectors.toNat * 512)

def layoutCheck (sectors : UInt64) (cap : Nat) : Cmd → Bool
  | .read a => decide (0 < cap) && fitsCheck sectors a (cap - 1)
  | .write a body => cap == 1 && fitsCheck sectors a body.length
  | .flush => cap == 1
  | .getId => cap == 21
  | _ => false

def supportsCheck (s : State) : Cmd → Bool
  | .unsupported => false
  | .flush => s.flush
  | _ => true

def channelCheck (r : ChainRequest) : Bool :=
  r.qIdx == 0 && r.capacity != 0 && decide (r.capacity < U32_MOD)

def checkRequest (sectors : UInt64) (s : State) (r : ChainRequest) : Bool :=
  let c := parse r.input
  channelCheck r && supportsCheck s c && layoutCheck sectors r.capacity c

/-- ASCII "lean-blk", padded to exactly twenty bytes. -/
def serial : List UInt8 := [108,101,97,110,45,98,108,107] ++ List.replicate 12 0

def written (s : State) (a : UInt64) (body : List UInt8) : State :=
  let d := writeBytes s.live (a.toNat * 512) body
  { s with live := d, stable := if s.flush then s.stable else d }

def synced (s : State) : State := { s with stable := s.live }

/-- Only the success path can change storage. -/
def success (s : State) (cap : Nat) : Cmd → State × List UInt8
  | .read a => (s, readBytes s.live (a.toNat * 512) (cap - 1) ++ [0])
  | .write a body => (written s a body, [0])
  | .flush => (synced s, [0])
  | .getId => (s, serial ++ [0])
  | _ => (s, [1]) -- unreachable under layoutCheck

/-- Preserve status position even for failed reads. Padding with zeroes is
the reference policy. The contract allows other values for the failed data. -/
def failure (cap : Nat) (status : UInt8) := List.replicate (cap - 1) 0 ++ [status]

def execute (sectors : UInt64) (s : State) (cap : Nat) (c : Cmd) : State × List UInt8 :=
  if supportsCheck s c then
    if layoutCheck sectors cap c && s.online then success s cap c
    else (s, failure cap 1)
  else (s, failure cap 2)

def handle (sectors : UInt64) (s : State) (q : Nat) (input : List UInt8)
    (_hasR _hasW : Bool) (cap : Nat) : DeviceChainResult State :=
  if q ≠ 0 then .fault s (.unexpectedQueue q)
  else if cap = 0 then .fault s .zeroWritableCapacity
  else if cap ≥ U32_MOD then .fault s (.responseLengthOverflow32 cap)
  else
    let (t, bs) := execute sectors s cap (parse input)
    .complete t bs

def protocol (sectors : UInt64) : DeviceProtocol State where
  profile := profile
  initState := initial
  onReset := fun s => configure s false
  onQueueReset := fun _ s => s
  onFeaturesLocked := fun bits s => configure s (hasFeatureBit bits 9)
  handleChain := handle sectors

/-! ## Declarative contract. None of the response or transition predicates
run the handler or derive their results from its execution. -/

def Payload (s : State) (cap : Nat) (bs : List UInt8) : Cmd → Prop
  | .read a => bs = readBytes s.live (a.toNat * 512) (cap - 1) ++ [0]
  | .write .. | .flush => bs = [0]
  | .getId => bs = serial ++ [0]
  | _ => False

/-- A failed data region is unspecified. The last byte alone reports the
error. This profile requires a full-length reply, including the status. -/
def Reply (sectors : UInt64) (s : State) (cap : Nat) (c : Cmd) (bs : List UInt8) : Prop :=
  (¬ Supports s c ∧ bs.getLast? = some 2) ∨
  (Supports s c ∧ (¬ Layout sectors cap c ∨ s.online = false) ∧ bs.getLast? = some 1) ∨
  (Supports s c ∧ Layout sectors cap c ∧ s.online = true ∧ Payload s cap bs c)

def Response (sectors : UInt64) (s : State) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  Channel r ∧ n = r.capacity ∧ bs.length = n ∧ Reply sectors s r.capacity (parse r.input) bs

def successPost (s t : State) : Cmd → Prop
  | .write a body =>
      t.live = writeBytes s.live (a.toNat * 512) body ∧
      t.stable = (if s.flush then s.stable else t.live) ∧
      t.flush = s.flush ∧ t.online = s.online
  | .flush =>
      t.live = s.live ∧ t.stable = s.live ∧ t.flush = s.flush ∧ t.online = s.online
  | .read _ | .getId => t = s
  | _ => False

def Next (s : State) (r : ChainRequest) (bs : List UInt8) (_n : Nat) (t : State) : Prop :=
  if bs.getLast? = some 0 then successPost s t (parse r.input) else t = s

def Fault (r : ChainRequest) : DeviceFaultReason → Prop
  | .unexpectedQueue q => q = r.qIdx ∧ r.qIdx ≠ 0
  | .zeroWritableCapacity => r.qIdx = 0 ∧ r.capacity = 0
  | .responseLengthOverflow32 n => r.qIdx = 0 ∧ r.capacity ≥ U32_MOD ∧ n = r.capacity
  | _ => False

/-- The driver reads the trailer from the committed guest memory. -/
def Accept (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  r.observed (writeConsumerStream r.mem r.writable bs) n = bs ∧
  n = r.capacity ∧ 0 < n ∧
  (bs.getLast? = some 0 ∨ bs.getLast? = some 1 ∨ bs.getLast? = some 2)

def opcode : Cmd → Option Op
  | .read _ => some .read
  | .write .. => some .write
  | .flush => some .flush
  | .getId => some .getId
  | _ => none

/-- Non-vacuity: an error is never a success. WRITE must change storage,
FLUSH must drain a dirty cache, and READ must return at least one sector. -/
def Effect (op : Op) (s t : State) (n : Nat) (seen : List UInt8) : Prop :=
  seen.getLast? = some 0 ∧
  match op with
  | .read => 513 ≤ n ∧ t = s
  | .write => n = 1 ∧ t.live ≠ s.live
  | .flush => n = 1 ∧ s.stable ≠ s.live ∧ t.stable = s.live
  | .getId => n = 21 ∧ seen = serial ++ [0]

def ModePost (enabled : Bool) (s t : State) : Prop :=
  t.live = s.live ∧ t.stable = s.live ∧ t.flush = enabled ∧ t.online = s.online

def contract (sectors : UInt64) : DeviceContract State where
  profile := profile
  Op := Op
  IsOp := fun op r => opcode (parse r.input) = some op
  Effect := Effect
  Inv := Inv
  DriverValid := Valid sectors
  -- Even a temporarily unavailable backend can return IOERR.
  Ready := fun _ _ => True
  ResponseValid := Response sectors
  Next := Next
  FaultAllowed := fun s r why t => t = s ∧ Fault r why
  DriverAccept := Accept
  ResetPost := ModePost false
  QueueResetPost := fun _ s t => t = s
  FeaturesPost := fun bits => ModePost (hasFeatureBit bits 9)

def payloadCheck (s : State) (cap : Nat) (bs : List UInt8) : Cmd → Bool
  | .read a => bs == readBytes s.live (a.toNat * 512) (cap - 1) ++ [0]
  | .write .. | .flush => bs == [0]
  | .getId => bs == serial ++ [0]
  | _ => false

def replyCheck (sectors : UInt64) (s : State) (cap : Nat) (c : Cmd) (bs : List UInt8) : Bool :=
  if supportsCheck s c then
    if layoutCheck sectors cap c && s.online then payloadCheck s cap bs c
    else bs.getLast? == some 1
  else bs.getLast? == some 2

def checkResponse (sectors : UInt64) (s : State) (r : ChainRequest)
    (bs : List UInt8) (n : Nat) : Bool :=
  channelCheck r && n == r.capacity && bs.length == n &&
    replyCheck sectors s r.capacity (parse r.input) bs

def model (sectors : UInt64) : DeviceModel State where
  protocol := protocol sectors
  HostStep := HostStep
  checkRequest := checkRequest sectors
  checkResponse := checkResponse sectors

end LeanVirtio.Device.Block
end
