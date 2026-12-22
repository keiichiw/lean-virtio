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
public import LeanVirtio.Proofs.Device.Runtime

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

variable {σ : Type}

/-- Every allowed completion exposes exactly its response when writable
addresses do not alias. In particular this works for split status buffers. -/
theorem ChainRequest.observe_commit (r : ChainRequest) (bs : List UInt8) (n : Nat)
    (hd : (flatRanges r.writable).Nodup) (bounds : ConsumerUsedLenSound r.writable bs n) :
    r.observed (writeConsumerStream r.mem r.writable bs) n = bs := by
  unfold ChainRequest.observed readByteStream writeConsumerStream
  rw [bounds.exact_used_len, writeConsumerBytes_eq_writeBytes]
  apply Strong.writeBytes_read_prefix_of_nodup _ _ _ hd
  rw [flatRanges_length]
  exact bounds.within_writable

theorem DeviceContract.observed {C : DeviceContract σ} {s t : σ} {r : ChainRequest}
    {m : ByteMem} {n : Nat} (hd : (flatRanges r.writable).Nodup)
    (ha : C.Allowed s r (.completed t m n)) :
    C.ResponseValid s r (r.observed m n) n ∧ C.Next s r (r.observed m n) n t := by
  obtain ⟨bs, hb, hn, bounds, rfl⟩ := ha
  rw [r.observe_commit bs n hd bounds]
  exact ⟨hb, hn⟩

/-- Extract the scheduling decision together with the raw execution equation. -/
theorem DeviceModel.poll_some_iff (M : DeviceModel σ) (s : σ) (r : ChainRequest)
    (out : DeviceExecOutcome σ) :
    M.poll s r = some out ↔ M.canStart s r.qIdx = true ∧ r.run M.protocol s = out := by
  unfold DeviceModel.poll
  split <;> simp_all

/-! ## Derived once for all single-chain models -/

namespace DeviceLaws
variable {C : DeviceContract σ} {M : DeviceModel σ}

theorem reachable_inv (L : DeviceLaws C M) {s : σ} (h : ProtocolReachable M s) :
    C.Inv s := by
  induction h with
  | init => exact L.init
  | host _ act ih => exact L.host _ _ ih act
  | @step s _ r ih =>
    by_cases h : C.MayStart s r.qIdx
    · exact L.preserves _ r _ ih (L.refines _ r ih h)
    · rw [L.idle _ r ih h]
      exact ih
  | reset => exact (L.reset _).2
  | queueReset _ q ih => exact (L.queueReset q _ ih).2
  | lock _ bits ih => exact (L.lock bits _ ih).2

/-- The scheduling decision is checked against a declarative condition. -/
theorem poll_wait_iff (L : DeviceLaws C M) (s : σ) (r : ChainRequest) :
    M.poll s r = none ↔ ¬ C.MayStart s r.qIdx := by
  simp [DeviceModel.poll, ← L.start_iff]

theorem poll_refines (L : DeviceLaws C M) (s : σ) (r : ChainRequest)
    (hi : C.Inv s) {out : DeviceExecOutcome σ} (he : M.poll s r = some out) :
    C.MayStart s r.qIdx ∧ C.Allowed s r out ∧ C.Inv (chainState out) := by
  obtain ⟨start, rfl⟩ := (M.poll_some_iff _ _ _).mp he
  have hs := (L.start_iff _ _).mp start
  have ha := L.refines s r hi hs
  exact ⟨hs, ha, L.preserves _ _ _ hi ha⟩

/-- The executor is total. A fault is impossible under these hypotheses.
This is a one-step result, with no assumption about a scheduler. -/
theorem progress (L : DeviceLaws C M) (s : σ) (r : ChainRequest)
    (hi : C.Inv s) (hv : C.DriverValid s r) (hr : C.Ready s r) :
    ∃ s' mem' n, r.run M.protocol s = .completed s' mem' n := by
  have ha := L.refines s r hi (L.ready_start s r hi hv hr)
  cases e : r.run M.protocol s with
  | completed s' mem' n => exact ⟨s', mem', n, rfl⟩
  | faulted s' mem' why =>
    rw [e] at ha
    exact (L.noFault s r why s' hi hv hr ha.1).elim

theorem poll_progress (L : DeviceLaws C M) (s : σ) (r : ChainRequest)
    (hi : C.Inv s) (hv : C.DriverValid s r) (hr : C.Ready s r) :
    ∃ t m n, M.poll s r = some (.completed t m n) := by
  obtain ⟨t, m, n, he⟩ := L.progress s r hi hv hr
  have hs := (L.start_iff _ _).mpr (L.ready_start s r hi hv hr)
  exact ⟨t, m, n, by rw [DeviceModel.poll, ite_eq_left hs, he]⟩

/-- Driver-to-device feasibility is a consequence of the executable witness.
The converse use of ALL permitted replies is the separate compatible field. -/
theorem serves (L : DeviceLaws C M) (s : σ) (r : ChainRequest)
    (hi : C.Inv s) (hv : C.DriverValid s r) (hr : C.Ready s r)
    (hd : (flatRanges r.writable).Nodup) :
    ∃ s' mem' n bs, r.run M.protocol s = .completed s' mem' n ∧
      C.Inv s' ∧ C.ResponseValid s r bs n ∧ C.Next s r bs n s' ∧
      C.DriverAccept r bs n ∧ mem' = writeConsumerStream r.mem r.writable bs ∧
      (∀ a, a ∉ (flatRanges r.writable).take n → mem' a = r.mem a) := by
  obtain ⟨s', mem', n, he⟩ := L.progress s r hi hv hr
  have ha := L.refines s r hi (L.ready_start s r hi hv hr)
  rw [he] at ha
  have hi' := L.preserves s r _ hi ha
  obtain ⟨bs, hb, hn, _, hm⟩ := ha
  exact ⟨s', mem', n, bs, he, hi', hb, hn, L.compatible s r bs n hi hv hd hb, hm,
    (execDeviceProtocolChain_writes_confined M.protocol s s' r.mem mem'
      r.qIdx r.readable r.writable n he).1⟩

/-- A certificate witnesses a real admitted operation, even if some
queues can stay idle indefinitely. -/
theorem admitted_witness (L : DeviceLaws C M) (op : C.Op) :
    ∃ s r t m n, ProtocolReachable M s ∧ C.IsOp op r ∧
      M.poll s r = some (.completed t m n) ∧ C.Effect op s t n (r.observed m n) := by
  obtain ⟨s, r, t, m, n, h, hop, _, _, _, he, effect⟩ := L.witnesses op
  exact ⟨s, r, t, m, n, h, hop, he, effect⟩

/-- In particular, an always-faulting model cannot have a certificate. -/
theorem reachable_completion (L : DeviceLaws C M) (op : C.Op) :
    ∃ s r s' mem' n, ProtocolReachable M s ∧ C.IsOp op r ∧
      r.run M.protocol s = .completed s' mem' n := by
  obtain ⟨s, r, s', mem', n, hs, hop, _, _, _, he, _⟩ := L.witnesses op
  exact ⟨s, r, s', mem', n, hs, hop, ((M.poll_some_iff _ _ _).mp he).2⟩

/-- No contract with these laws admits an executor that always faults.
The witness for the operation and the nonempty operation type both matter. -/
theorem rejects_always_fault
    (hf : ∀ s (r : ChainRequest), ∃ t m why, r.run M.protocol s = .faulted t m why) :
    ¬ DeviceLaws C M := by
  intro L
  obtain ⟨op⟩ := L.nonempty
  obtain ⟨s, r, _, _, _, _, _, he⟩ := L.reachable_completion op
  obtain ⟨_, _, _, herr⟩ := hf s r
  rw [he] at herr
  contradiction

end DeviceLaws

/-! ## Generic lift to the standard PCI and MMIO runtimes

The protocol relation over-approximates the possible device states.
At a bridge step we either stutter, execute a lifecycle hook, or take the
state of a checked chain. The bridge can discard a tentative completion.
The two trace theorems therefore establish BOTH the existing transport
invariant and the new device-state invariant. -/

namespace ProtocolReachable
variable {M : DeviceModel σ} {s s' : σ} {m m' : ByteMem}
  {q n : Nat} {rd wr : List GuestRange} {why : DeviceFaultReason}

private theorem complete (h : ProtocolReachable M s)
    (he : execDeviceProtocolChain M.protocol s m q rd wr = .completed s' m' n) :
    ProtocolReachable M s' := by
  have hx := h.step ⟨m, q, rd, wr⟩
  unfold ChainRequest.run at hx
  dsimp only at hx
  rw [he] at hx
  exact hx

private theorem fault (h : ProtocolReachable M s)
    (he : execDeviceProtocolChain M.protocol s m q rd wr = .faulted s' m' why) :
    ProtocolReachable M s' := by
  have hx := h.step ⟨m, q, rd, wr⟩
  unfold ChainRequest.run at hx
  dsimp only at hx
  rw [he] at hx
  exact hx

private theorem pciSplit (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (i : UInt16) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepPciDeviceCompleteSplit M.protocol cfg pol ds qIdx i).1.devState := by
  unfold stepPciDeviceCompleteSplit
  dsimp only
  repeat' first | exact h | (split <;> try dsimp only)
  all_goals first | (apply complete h <;> assumption) | (apply fault h <;> assumption)

private theorem pciPacked (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (i : Nat) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepPciDeviceCompletePacked M.protocol cfg pol ds qIdx i).1.devState := by
  unfold stepPciDeviceCompletePacked
  dsimp only
  repeat' first | exact h | (split <;> try dsimp only)
  all_goals first | (apply complete h <;> assumption) | (apply fault h <;> assumption)

private theorem pciQueue (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : DeviceQueueAction) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepPciDeviceQueue M.protocol cfg pol ds act).1.devState := by
  cases act <;> simp only [stepPciDeviceQueue]
  all_goals
    repeat' first
      | exact h
      | (apply pciSplit; exact h)
      | (apply pciPacked; exact h)
      | (split <;> try dsimp only)

theorem pciStep (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (act : PciDeviceAction) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepPciDevice M.protocol cfg pol ds act).1.devState := by
  cases act with
  | queue a => exact pciQueue cfg pol ds a h
  | transport a kick =>
    simp only [stepPciDevice]
    repeat' first
      | exact h
      | exact h.reset
      | exact h.lock _
      | exact h.queueReset _
      | (split <;> try dsimp only)

private theorem mmioSplit (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (i : UInt16) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepMmioDeviceCompleteSplit M.protocol cfg pol ds qIdx i).1.devState := by
  unfold stepMmioDeviceCompleteSplit
  dsimp only
  repeat' first | exact h | (split <;> try dsimp only)
  all_goals first | (apply complete h <;> assumption) | (apply fault h <;> assumption)

private theorem mmioPacked (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (i : Nat) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepMmioDeviceCompletePacked M.protocol cfg pol ds qIdx i).1.devState := by
  unfold stepMmioDeviceCompletePacked
  dsimp only
  repeat' first | exact h | (split <;> try dsimp only)
  all_goals first | (apply complete h <;> assumption) | (apply fault h <;> assumption)

private theorem mmioQueue (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : DeviceQueueAction) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepMmioDeviceQueue M.protocol cfg pol ds act).1.devState := by
  cases act <;> simp only [stepMmioDeviceQueue]
  all_goals
    repeat' first
      | exact h
      | (apply mmioSplit; exact h)
      | (apply mmioPacked; exact h)
      | (split <;> try dsimp only)

theorem mmioStep (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (act : MmioDeviceAction) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (stepMmioDevice M.protocol cfg pol ds act).1.devState := by
  cases act with
  | queue a => exact mmioQueue cfg pol ds a h
  | transport a kick =>
    simp only [stepMmioDevice]
    repeat' first
      | exact h
      | exact h.reset
      | exact h.lock _
      | exact h.queueReset _
      | (split <;> try dsimp only)

end ProtocolReachable

private theorem tracePreserves {S A B : Type} (step : S → A → S × B) (P : S → Prop)
    (closed : ∀ s a, P s → P (step s a).1)
    (acts : List A) (start : S) (log : List B) (h : P start) :
    P (acts.foldl (fun (s, acc) a =>
      let (s', res) := step s a
      (s', acc ++ [res])) (start, log)).1 := by
  induction acts generalizing start log with
  | nil => exact h
  | cons a _ ih => exact ih _ _ (closed start a h)

namespace DeviceLaws
variable {C : DeviceContract σ} {M : DeviceModel σ}

theorem pci_trace (L : DeviceLaws C M) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (mem : ByteMem) (acts : List PciDeviceAction) (hc : DeviceProfilePciConfigProp C.profile cfg) :
    let ds := (runPciDeviceTrace M.protocol cfg pol (initPciDeviceState M.protocol cfg mem) acts).1
    PciDeviceInv M.protocol cfg ds ∧ C.Inv ds.devState := by
  constructor
  · apply T_pciDevice_trace_preserves_inv
    apply initPciDeviceState_inv
    rw [L.profile, DeviceProfile.pciConfigValid_iff]
    exact hc
  · apply L.reachable_inv
    exact tracePreserves (stepPciDevice M.protocol cfg pol)
      (fun ds => ProtocolReachable M ds.devState)
      (ProtocolReachable.pciStep cfg pol) acts (initPciDeviceState M.protocol cfg mem) [] .init

theorem mmio_trace (L : DeviceLaws C M) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (mem : ByteMem) (acts : List MmioDeviceAction) (hc : DeviceProfileMmioConfigProp C.profile cfg) :
    let ds := (runMmioDeviceTrace M.protocol cfg pol (initMmioDeviceState M.protocol cfg mem) acts).1
    MmioDeviceInv M.protocol cfg ds ∧ C.Inv ds.devState := by
  constructor
  · apply T_mmioDevice_trace_preserves_inv
    apply initMmioDeviceState_inv
    rw [L.profile, DeviceProfile.mmioConfigValid_iff]
    exact hc
  · apply L.reachable_inv
    exact tracePreserves (stepMmioDevice M.protocol cfg pol)
      (fun ds => ProtocolReachable M ds.devState)
      (ProtocolReachable.mmioStep cfg pol) acts (initMmioDeviceState M.protocol cfg mem) [] .init

end DeviceLaws

theorem runDeviceActions_preserves {S A B : Type} (step : S → A → S × B)
    (Inv : S → Prop) (closed : ∀ s a, Inv s → Inv (step s a).1)
    (s : S) (acts : List A) (h : Inv s) : Inv (runDeviceActions step s acts).1 := by
  induction acts generalizing s with
  | nil => exact h
  | cons a _ ih => exact ih _ (closed s a h)

theorem RuntimeLaws.trace {σ S A B : Type}
    {C : DeviceContract σ} {M : DeviceModel σ}
    {step : S → A → S × B} {project : S → σ} {Inv : S → Prop} {start : S}
    (L : RuntimeLaws C M step project Inv start) (as : List A) :
    let s := (runDeviceActions step start as).1
    Inv s ∧ ProtocolReachable M (project s) ∧ C.Inv (project s) := by
  have reachable := runDeviceActions_preserves step (fun s => ProtocolReachable M (project s))
    L.project_step start as (by rw [L.project_init]; exact .init)
  exact ⟨runDeviceActions_preserves step Inv L.closed start as L.init,
    reachable, L.device.reachable_inv reachable⟩

end LeanVirtio.Device

end
