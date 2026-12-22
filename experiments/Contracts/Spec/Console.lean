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
public import LeanVirtio.Spec.Device.Console.Protocol

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-- Driver control transitions before accounting for transfer bytes. A message
sent in the device-to-driver direction has no control-TX transition. -/
def ConsoleCtlStep (s : ConsoleState) (msg : ConsoleControlMsg) (s' : ConsoleState) : Prop :=
  match msg with
  | .deviceReady ok =>
      s.multiport = true ∧
      s' = { s with driverDeviceReady := ok }
  | .portReady pid ok =>
      s.multiport = true ∧ s.driverDeviceReady = true ∧
      ∃ p, lookupConsolePort s.ports pid.toNat = some p ∧
        s' = { s with ports := updateConsolePort s.ports { p with driverReady := ok } }
  | .portOpen pid opened =>
      s.multiport = true ∧ s.driverDeviceReady = true ∧
      ∃ p, lookupConsolePort s.ports pid.toNat = some p ∧ p.driverReady = true ∧
        s' = { s with
          ports := updateConsolePort s.ports { p with guestOpen := opened }
          pendingConsolePortOpen := if opened then
            s.pendingConsolePortOpen.filter (fun id => id != pid.toNat)
          else s.pendingConsolePortOpen }
  | .deviceAdd _ | .deviceRemove _ | .consolePort _ _ | .resize _ _ _ | .portName _ _ => False

def ConsoleCtlValid (s : ConsoleState) (bs : List UInt8) : Prop :=
  ∃ msg s', decodeConsoleControlMsg? bs = some msg ∧ ConsoleCtlStep s msg s'

def consoleCtlCheck (s : ConsoleState) (bs : List UInt8) : Bool :=
  ((decodeConsoleControlMsg? bs).bind (applyConsoleDriverControl s)).isSome

open LeanVirtio LeanVirtio.Transport

/-- Operation classes for a fixed configuration. A single-port device has
no control operations to demonstrate. Port numbers are universally quantified
by the laws, while witnesses are per role. -/
inductive ConsoleOp (multi : Bool) where
  | rx
  | tx
  | controlRx (enabled : multi = true)
  | controlTx (enabled : multi = true)

def consoleIsOp {m : Bool} (op : ConsoleOp m) (r : ChainRequest) : Prop :=
  match op, consoleQueueRole r.qIdx with
  | .rx, .receiveq _ | .tx, .transmitq _ | .controlRx _, .controlRx
  | .controlTx _, .controlTx => True
  | _, _ => False

def consoleEffect {m : Bool} (op : ConsoleOp m) (s t : ConsoleState) (n : Nat) : Prop :=
  match op with
  | .rx => 0 < n ∧ t.rxBytesServed = s.rxBytesServed + n
  | .tx => n = 0 ∧ s.txBytesConsumed < t.txBytesConsumed
  | .controlRx _ => 0 < n ∧ s.pendingControlRx.length = t.pendingControlRx.length + 1
  | .controlTx _ => n = 0 ∧ s.driverDeviceReady = false ∧ t.driverDeviceReady = true

/-- Successful auxiliary transitions. Transport status, register permissions
and IRQ delivery are handled separately by the mixed runtime. -/
inductive ConsoleAux : ConsoleState → ConsoleState → Prop where
  | emit {s t} (msg : ConsoleControlMsg) (h : emitConsoleDeviceControl s msg = some t) :
      ConsoleAux s t
  | inject {s t} (pid : Nat) (bs : List UInt8) (h : enqueueConsoleRxBytes? s pid bs = some t) :
      ConsoleAux s t
  | resize {s t} (cols rows : UInt16) (h : resizeConsoleSinglePort s cols rows = some t) :
      ConsoleAux s t
  | emergency (s : ConsoleState) (v : UInt32) : ConsoleAux s (applyConsoleEmergWrite s v)

def consoleDriverValid (s : ConsoleState) (r : ChainRequest) : Prop :=
  consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true ∧
  match consoleQueueRole r.qIdx with
  | .receiveq _ | .controlRx => ConsoleReceiveqRequestValid .oasisStrict r.readable r.writable
  | .transmitq _ => ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable
  | .controlTx => ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable ∧
      ConsoleCtlValid s r.input

def consoleCheckRequest (s : ConsoleState) (r : ChainRequest) : Bool :=
  consoleQueueValid s.multiport s.maxNrPorts r.qIdx &&
  match consoleQueueRole r.qIdx with
  | .receiveq _ | .controlRx => consoleReceiveqRequestCheck .oasisStrict r.readable r.writable
  | .transmitq _ => consoleTransmitqRequestCheck .oasisStrict r.readable r.writable
  | .controlTx => consoleTransmitqRequestCheck .oasisStrict r.readable r.writable &&
      consoleCtlCheck s r.input

/-- Ready for a non-faulting step. Empty queues and closed ports may complete
with zero bytes. A control message, when present, must fit as a whole. -/
def consoleReady (s : ConsoleState) (r : ChainRequest) : Prop :=
  consoleQueueRole r.qIdx = .controlRx →
    ∀ bs rest, s.pendingControlRx = bs :: rest → bs.length ≤ r.capacity ∧ bs.length < U32_MOD

def consoleRxSource (s : ConsoleState) (pid : Nat) : List UInt8 :=
  match lookupConsolePort s.ports pid with
  | none => []
  | some p => if p.driverReady && p.hostOpen then p.rxPending else []

/-- An ordinary RX may return a prefix. A nonempty control RX queue supplies
exactly its first message. Neither form of TX returns a guest payload. -/
def consoleReply (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  ConsoleReceiveqResponseValid r.writable bs n ∧
  match consoleQueueRole r.qIdx with
  | .receiveq pid => bs = (consoleRxSource s pid).take n
  | .controlRx => bs = s.pendingControlRx.headD []
  | .transmitq _ | .controlTx => bs = []

def consoleCheckReply (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Bool :=
  consoleReceiveqResponseCheck r.writable bs.length n &&
  match consoleQueueRole r.qIdx with
  | .receiveq pid => bs == (consoleRxSource s pid).take n
  | .controlRx => bs == s.pendingControlRx.headD []
  | .transmitq _ | .controlTx => bs.isEmpty

def consoleIdle (s : ConsoleState) : ConsoleState := { s with requestsServed := s.requestsServed + 1 }

/-- The postcondition tracks the actual transferred prefix, not the model's
choice to fill as much as possible. -/
def consoleNext (s : ConsoleState) (r : ChainRequest) (_bs : List UInt8) (n : Nat)
    (t : ConsoleState) : Prop :=
  match consoleQueueRole r.qIdx with
  | .receiveq pid =>
    match lookupConsolePort s.ports pid with
    | none => t = consoleIdle s
    | some p =>
      if p.driverReady && p.hostOpen then
        t = { s with ports := updateConsolePort s.ports { p with rxPending := p.rxPending.drop n }
                     rxBytesServed := s.rxBytesServed + n, requestsServed := s.requestsServed + 1 }
      else t = consoleIdle s
  | .transmitq pid =>
    match lookupConsolePort s.ports pid with
    | none => t = consoleIdle s
    | some p =>
      if p.driverReady && p.guestOpen then
        t = { s with ports := updateConsolePort s.ports { p with txLog := p.txLog ++ r.input }
                     txBytesConsumed := s.txBytesConsumed + r.input.length
                     requestsServed := s.requestsServed + 1 }
      else t = consoleIdle s
  | .controlRx =>
    t = { s with pendingControlRx := s.pendingControlRx.drop 1
                 rxBytesServed := s.rxBytesServed + n, requestsServed := s.requestsServed + 1 }
  | .controlTx =>
    ∃ msg u, decodeConsoleControlMsg? r.input = some msg ∧ ConsoleCtlStep s msg u ∧
      t = { u with txBytesConsumed := u.txBytesConsumed + r.input.length
                   requestsServed := u.requestsServed + 1 }

/-- Independent description of the strict handler's errors, including the
priority of wrong queue, direction, capacity, and control validation. -/
def consoleFault (s : ConsoleState) (r : ChainRequest) (why : DeviceFaultReason) : Prop :=
  if consoleQueueValid s.multiport s.maxNrPorts r.qIdx then
    match consoleQueueRole r.qIdx with
    | .receiveq _ | .controlRx =>
      if r.readable ≠ [] then why = .forbiddenReadableBuffers r.input.length
      else if r.capacity = 0 then why = .zeroWritableCapacity
      else consoleQueueRole r.qIdx = .controlRx ∧
        ∃ bs tail, s.pendingControlRx = bs :: tail ∧
          ((r.capacity < bs.length ∧ why = .invalidControlMessage 1) ∨
           (bs.length ≤ r.capacity ∧ U32_MOD ≤ bs.length ∧ why = .responseLengthOverflow32 bs.length))
    | .transmitq _ | .controlTx =>
      if r.writable ≠ [] then why = .forbiddenWritableBuffers r.capacity
      else consoleQueueRole r.qIdx = .controlTx ∧
        ((decodeConsoleControlMsg? r.input = none ∧ why = .invalidControlMessage 2) ∨
         ((∃ msg, decodeConsoleControlMsg? r.input = some msg ∧ ¬ ∃ t, ConsoleCtlStep s msg t) ∧
           why = .invalidControlMessage 3))
  else why = .unexpectedQueue r.qIdx

def consoleAccepts (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  let observed := readByteStream (writeConsumerStream r.mem r.writable bs) r.writable
  observed.take n = bs ∧ n = bs.length ∧
    match consoleQueueRole r.qIdx with
    | .transmitq _ | .controlTx => n = 0
    | .receiveq _ | .controlRx => n ≤ r.capacity

def consoleContract (cfg : ConsoleConfig) : DeviceContract ConsoleState where
  profile := consoleProfile
  Op := ConsoleOp cfg.multiport
  IsOp := consoleIsOp
  Effect := fun op s t n _ => consoleEffect op s t n
  Inv := ConsolePortLifecycleInv
  DriverValid := consoleDriverValid
  Ready := consoleReady
  ResponseValid := consoleReply
  Next := fun s r bs n t =>
    consoleDriverValid s r ∧ consoleReady s r ∧ consoleNext s r bs n t
  FaultAllowed := fun s r why t => t = s ∧ consoleFault s r why
  DriverAccept := consoleAccepts
  ResetPost := fun _ t => t = initConsoleState cfg
  QueueResetPost := fun _ s t => t = s
  FeaturesPost := fun bits s t =>
    t.multiport = (cfg.multiport && hasFeatureBit bits VIRTIO_CONSOLE_F_MULTIPORT) ∧
    t.emergLog = s.emergLog ∧
    (hasFeatureBit bits VIRTIO_CONSOLE_F_MULTIPORT = false →
      t.multiport = false ∧ consolePortDriverReady t.ports 0 = true ∧
      (∀ q ≥ 2, consoleQueueValid t.multiport t.maxNrPorts q = false))

def consoleModel (cfg : ConsoleConfig) : DeviceModel ConsoleState where
  protocol := consoleProtocol cfg
  HostStep := ConsoleAux
  checkRequest := consoleCheckRequest
  checkResponse := consoleCheckReply

/-- This strengthening at the handler boundary also proves the converse:
under the strict policy a completion implies request validity and readiness.
Thus neither the request checker nor Ready can silently omit a success case. -/
def ConsoleResult (s : ConsoleState) (r : ChainRequest) : DeviceChainResult ConsoleState → Prop
  | .complete t bs => consoleDriverValid s r ∧ consoleReady s r ∧
      consoleReply s r bs bs.length ∧ consoleNext s r bs bs.length t
  | .fault t why => t = s ∧ consoleFault s r why

def consoleHandle (cfg : ConsoleConfig) (s : ConsoleState) (r : ChainRequest) :=
  handleConsoleChain cfg s r.qIdx r.input (!r.readable.isEmpty) (!r.writable.isEmpty) r.capacity

/-- Every queued control RX frame decodes, including variable-length port names. -/
def PendingDecodable (s : ConsoleState) : Prop :=
  ∀ bs ∈ s.pendingControlRx, ∃ m, decodeConsoleControlMsg? bs = some m

end LeanVirtio.Device

end
