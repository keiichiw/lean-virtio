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

public import LeanVirtio.Spec.Device.Framework

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-! ## Common interface -/

/-- The memory snapshot belongs to the executor. The device handler still sees
only the byte stream, direction flags and capacity through DeviceProtocol. -/
structure ChainRequest where
  mem : ByteMem
  qIdx : Nat
  readable : List GuestRange
  writable : List GuestRange

def ChainRequest.run {σ : Type} (r : ChainRequest) (p : DeviceProtocol σ) (s : σ) :=
  execDeviceProtocolChain p s r.mem r.qIdx r.readable r.writable

def ChainRequest.input (r : ChainRequest) := readByteStream r.mem r.readable
def ChainRequest.capacity (r : ChainRequest) := totalRangeBytes r.writable

/-- Recover only the used prefix from the actual post-execution guest memory. -/
def ChainRequest.observed (r : ChainRequest) (mem' : ByteMem) (n : Nat) :=
  (readByteStream mem' r.writable).take n

/-- Declarative obligations. ResponseValid deliberately has no dependency on
the reference handler, so it can describe multiple permitted responses.
Next describes the bookkeeping effect of a particular permitted response. -/
structure DeviceContract (σ : Type) where
  profile : DeviceProfile
  Op : Type
  IsOp : Op → ChainRequest → Prop
  /-- A successful example may inspect the bytes actually delivered to the driver. -/
  Effect : Op → σ → σ → Nat → List UInt8 → Prop
  Inv : σ → Prop
  DriverValid : σ → ChainRequest → Prop
  /-- Scheduling precedes descriptor consumption. A false predicate means
  leave this queue alone, including its available and used indices. -/
  MayStart : σ → Nat → Prop := fun _ _ => True
  Ready : σ → ChainRequest → Prop
  ResponseValid : σ → ChainRequest → List UInt8 → Nat → Prop
  Next : σ → ChainRequest → List UInt8 → Nat → σ → Prop
  FaultAllowed : σ → ChainRequest → DeviceFaultReason → σ → Prop
  DriverAccept : ChainRequest → List UInt8 → Nat → Prop
  ResetPost : σ → σ → Prop
  QueueResetPost : Nat → σ → σ → Prop
  FeaturesPost : Nat → σ → σ → Prop

/-- Executable entry points, separate from the independent predicates. -/
structure DeviceModel (σ : Type) where
  protocol : DeviceProtocol σ
  /-- Graph of the auxiliary host operations used in protocol witnesses. -/
  HostStep : σ → σ → Prop := fun _ _ => False
  canStart : σ → Nat → Bool := fun _ _ => true
  checkRequest : σ → ChainRequest → Bool
  checkResponse : σ → ChainRequest → List UInt8 → Nat → Bool

variable {σ : Type}

/-- None means no execution took place. This is distinct from both a
zero-length completion and a fault, and carries no memory or state update. -/
def DeviceModel.poll (M : DeviceModel σ) (s : σ) (r : ChainRequest) :
    Option (DeviceExecOutcome σ) :=
  if M.canStart s r.qIdx then some (r.run M.protocol s) else none

/-- Relate an actual memory commit to an allowed response. In particular,
a length-only check cannot establish the equation about the new memory. -/
def DeviceContract.Allowed (C : DeviceContract σ) (s : σ) (r : ChainRequest) :
    DeviceExecOutcome σ → Prop
  | .completed s' mem' n =>
      ∃ bs, C.ResponseValid s r bs n ∧ C.Next s r bs n s' ∧
        ConsumerUsedLenSound r.writable bs n ∧
        mem' = writeConsumerStream r.mem r.writable bs
  | .faulted s' mem' reason => C.FaultAllowed s r reason s' ∧ mem' = r.mem

def chainState : DeviceExecOutcome σ → σ
  | .completed s _ _ | .faulted s _ _ => s

/-- Protocol reachability over-approximates runtime reachability. The hook
arguments are unrestricted, and no queue is assumed to have been enabled.
A protocol witness alone does not imply a legal PCI/MMIO setup trace. -/
inductive ProtocolReachable (M : DeviceModel σ) : σ → Prop where
  | init : ProtocolReachable M M.protocol.initState
  | host {s t} (h : ProtocolReachable M s) (act : M.HostStep s t) : ProtocolReachable M t
  | step {s} (h : ProtocolReachable M s) (r : ChainRequest) :
      ProtocolReachable M (chainState (r.run M.protocol s))
  | reset {s} (h : ProtocolReachable M s) : ProtocolReachable M (M.protocol.onReset s)
  | queueReset {s} (h : ProtocolReachable M s) (q : Nat) :
      ProtocolReachable M (M.protocol.onQueueReset q s)
  | lock {s} (h : ProtocolReachable M s) (bits : Nat) :
      ProtocolReachable M (M.protocol.onFeaturesLocked bits s)

/-- A successful operation needs a reachable state and the effect as seen
in guest memory. The guarded poll must have admitted the request. An unguarded callback
result alone cannot witness service. -/
def DeviceContract.HasWitness (C : DeviceContract σ) (M : DeviceModel σ) (op : C.Op) : Prop :=
  ∃ s r s' mem' n, ProtocolReachable M s ∧ C.IsOp op r ∧
    C.DriverValid s r ∧ C.Ready s r ∧ (flatRanges r.writable).Nodup ∧
    M.poll s r = some (.completed s' mem' n) ∧ C.Effect op s s' n (r.observed mem' n)

/-- All fields are mandatory. We prove progress from refinement and the
exclusion of faults on ready, valid inputs rather than storing it twice. -/
structure DeviceLaws (C : DeviceContract σ) (M : DeviceModel σ) : Prop where
  profile : M.protocol.profile = C.profile
  request_iff : ∀ s r, M.checkRequest s r = true ↔ C.DriverValid s r
  response_iff : ∀ s r bs n, M.checkResponse s r bs n = true ↔ C.ResponseValid s r bs n
  init : C.Inv M.protocol.initState
  reset : ∀ s, C.ResetPost s (M.protocol.onReset s) ∧ C.Inv (M.protocol.onReset s)
  queueReset : ∀ q s, C.Inv s →
    C.QueueResetPost q s (M.protocol.onQueueReset q s) ∧ C.Inv (M.protocol.onQueueReset q s)
  lock : ∀ bits s, C.Inv s →
    C.FeaturesPost bits s (M.protocol.onFeaturesLocked bits s) ∧
    C.Inv (M.protocol.onFeaturesLocked bits s)
  host : ∀ s t, C.Inv s → M.HostStep s t → C.Inv t
  start_iff : ∀ s q, M.canStart s q = true ↔ C.MayStart s q
  ready_start : ∀ s r, C.Inv s → C.DriverValid s r → C.Ready s r → C.MayStart s r.qIdx
  /-- Only admitted work reaches the handler through poll or the guarded bridges. -/
  refines : ∀ s (r : ChainRequest), C.Inv s → C.MayStart s r.qIdx → C.Allowed s r (r.run M.protocol s)
  /-- The total, unguarded upstream protocol is also used in the conservative
  reachability relation. Its otherwise unreachable fallback must preserve state. -/
  idle : ∀ s (r : ChainRequest), C.Inv s → ¬ C.MayStart s r.qIdx → chainState (r.run M.protocol s) = s
  preserves : ∀ s r out, C.Inv s → C.Allowed s r out → C.Inv (chainState out)
  noFault : ∀ s r reason s', C.Inv s → C.DriverValid s r → C.Ready s r →
    ¬ C.FaultAllowed s r reason s'
  compatible : ∀ s r bs n, C.Inv s → C.DriverValid s r → (flatRanges r.writable).Nodup →
    C.ResponseValid s r bs n → C.DriverAccept r bs n
  nonempty : Nonempty C.Op
  witnesses : ∀ op : C.Op, C.HasWitness M op

/-- Keep all outcomes in order, including rejected operations. -/
def runDeviceActions {S A B : Type} (step : S → A → S × B) (s : S) : List A → S × List B
  | [] => (s, [])
  | a :: rest =>
    let (s', out) := step s a
    let (last, outs) := runDeviceActions step s' rest
    (last, out :: outs)

/-- A device-specific runtime may intercept transport operations or accept
additional events. Require a proof that its projected states are still
reachable in the certified protocol, and that its coupling invariant holds. -/
structure RuntimeLaws {σ S A B : Type}
    (C : DeviceContract σ) (M : DeviceModel σ)
    (step : S → A → S × B) (project : S → σ) (Inv : S → Prop) (start : S) : Prop where
  device : DeviceLaws C M
  init : Inv start
  project_init : project start = M.protocol.initState
  closed : ∀ s a, Inv s → Inv (step s a).1
  project_step : ∀ s a, ProtocolReachable M (project s) →
    ProtocolReachable M (project (step s a).1)

end LeanVirtio.Device

end
