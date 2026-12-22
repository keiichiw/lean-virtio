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

public import Contracts.Proofs.Framework
public import Contracts.Spec.Entropy
public import LeanVirtio.Proofs.Device.Entropy.Runtime

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-! ## Entropy proofs -/

/-- Stronger than the healthy-source certificate below. Even on an empty
source, an invalid request or a zero chunk limit, every outcome is accounted for. -/
theorem entropy_refines (cfg : EntropyConfig) (strict : cfg.policy = .oasisStrict)
    (s : EntropyState) (r : ChainRequest) :
    (entropyContract cfg).Allowed s r (r.run (entropyProtocol cfg) s) := by
  by_cases hq : r.qIdx = ENTROPY_REQUESTQ
  · by_cases hd : r.readable = []
    · by_cases hz : totalRangeBytes r.writable = 0
      · have he : r.run (entropyProtocol cfg) s = .faulted s r.mem .zeroWritableCapacity := by
          simp [ChainRequest.run, execDeviceProtocolChain, entropyProtocol,
            handleEntropyChain, strict, EntropyPolicy.oasisStrict, hq, hd, hz]
        rw [he]
        exact ⟨⟨rfl, hq, hd, hz⟩, rfl⟩
      have pos := Nat.pos_of_ne_zero hz
      have valid : entropyValid r := ⟨hq, hd, pos⟩
      by_cases ready : entropyReady cfg
      · have chunk : ∀ k, cfg.maxChunk = some k → 1 ≤ k := by
          intro k hk
          exact Nat.pos_of_ne_zero (fun e => ready.2 (hk.trans (congrArg some e)))
        have req : EntropyDriverRequestValid cfg.policy r.readable r.writable := by
          rw [strict]
          exact valid.2
        obtain ⟨hexec, hresp, _⟩ := T_entropy_step_compliant cfg s r.mem
          r.readable r.writable req ready.1 chunk
        unfold ChainRequest.run
        rw [hq, hexec]
        exact ⟨_, hresp, ⟨valid, ready, rfl, rfl, rfl⟩,
          (T_entropy_response_bounds_and_consumer_sound hresp).2.2.2.1, rfl⟩
      · have broken : cfg.pool = [] ∨ cfg.maxChunk = some 0 := by
          by_cases hp : cfg.pool = []
          · exact Or.inl hp
          exact Or.inr (Classical.byContradiction fun hc => ready ⟨hp, hc⟩)
        have he : r.run (entropyProtocol cfg) s = .faulted s r.mem .emptyEntropySource := by
          rcases broken with hp | hc
          · simp [ChainRequest.run, execDeviceProtocolChain, entropyProtocol, handleEntropyChain,
              strict, EntropyPolicy.oasisStrict, hq, hd, hz, hp]
          · simp [ChainRequest.run, execDeviceProtocolChain, entropyProtocol, handleEntropyChain,
              strict, EntropyPolicy.oasisStrict, hq, hd, hz, entropyTargetFillLen, hc]
        rw [he]
        exact ⟨⟨rfl, valid, ready⟩, rfl⟩
    · have he : r.run (entropyProtocol cfg) s =
          .faulted s r.mem (.forbiddenReadableBuffers (readByteStream r.mem r.readable).length) := by
        simp [ChainRequest.run, execDeviceProtocolChain, entropyProtocol, handleEntropyChain,
          strict, EntropyPolicy.oasisStrict, hq, hd]
      rw [he]
      exact ⟨⟨rfl, hq, hd, rfl⟩, rfl⟩
  · have he : r.run (entropyProtocol cfg) s = .faulted s r.mem (.unexpectedQueue r.qIdx) := by
      simp [ChainRequest.run, execDeviceProtocolChain, entropyProtocol, handleEntropyChain,
        bne_iff_ne, hq]
    rw [he]
    exact ⟨⟨rfl, rfl, hq⟩, rfl⟩

theorem entropy_preserves (cfg : EntropyConfig) (s : EntropyState)
    (r : ChainRequest) (out : DeviceExecOutcome EntropyState) (hi : entropyInv s)
    (ha : (entropyContract cfg).Allowed s r out) : entropyInv (chainState out) := by
  cases out with
  | faulted s' _ _ =>
    change entropyInv s'
    rw [show s' = s from ha.1.1]
    exact hi
  | completed s' _ n =>
    obtain ⟨bs, hr, hn, _, _⟩ := ha
    have pos := (T_entropy_response_bounds_and_consumer_sound
      (show EntropyDeviceResponseValid r.writable bs n from hr)).1
    obtain ⟨_, _, hcur, htotal, hcount⟩ := hn
    obtain ⟨h1, h2⟩ := hi
    change s'.cursor = s'.totalBytesServed ∧ s'.requestsServed ≤ s'.totalBytesServed
    rw [hcur, htotal, hcount]
    omega

theorem entropy_noFault (cfg : EntropyConfig) (r : ChainRequest) (why : DeviceFaultReason)
    (hv : entropyValid r) (hr : entropyReady cfg) : ¬ entropyFault cfg r why := by
  have hd : r.readable = [] := hv.2.no_readable
  have hz := Nat.ne_of_gt hv.2.has_writable_cap
  cases why <;> simp [entropyFault, hv.1, hd, hz, hr]

/-- A certificate for every healthy strict configuration, including arbitrary
nonempty pools and optional positive caps. Readiness is required for the
operation witness, not for preservation, refinement, or compatibility. -/
theorem entropy_certified (cfg : EntropyConfig) (strict : cfg.policy = .oasisStrict)
    (ready : entropyReady cfg) : DeviceLaws (entropyContract cfg) (entropyModel cfg) where
  profile := rfl
  request_iff := by
    intro s r
    change ((r.qIdx == ENTROPY_REQUESTQ) &&
      entropyDriverRequestCheck cfg.policy r.readable r.writable) = true ↔ entropyValid r
    rw [strict, Bool.and_eq_true, beq_iff_eq, entropyDriverRequestCheck_iff]
    rfl
  response_iff := fun _ r bs n => entropyDeviceResponseCheck_iff r.writable bs n
  init := ⟨rfl, Nat.le_refl 0⟩
  reset := fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, Nat.le_refl 0⟩
  queueReset := fun _ _ hi => ⟨rfl, hi⟩
  lock := fun _ _ hi => ⟨rfl, hi⟩
  host := fun _ _ _ h => False.elim h
  start_iff := fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  ready_start := fun _ _ _ _ _ => trivial
  idle := fun _ _ _ h => (h trivial).elim
  refines := fun s r _ _ => entropy_refines cfg strict s r
  preserves := entropy_preserves cfg
  noFault := fun _ r reason _ _ hv hr hf => entropy_noFault cfg r reason hv hr hf.2
  compatible := by
    intro _ r bs n _ _ hd hb
    obtain ⟨heq, hconsume, _⟩ :=
      T_entropy_driver_roundtrip_under_nodup r.mem r.writable bs n hd hb
    exact ⟨heq, hconsume⟩
  nonempty := ⟨EntropyOp.fill⟩
  witnesses := by
    intro op
    cases op
    let r : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0x2000, 1⟩]⟩
    have ok : EntropyDriverRequestValid cfg.policy r.readable r.writable := by
      rw [strict]; exact ⟨rfl, by decide⟩
    have chunk : ∀ k, cfg.maxChunk = some k → 1 ≤ k :=
      fun _ h => Nat.pos_of_ne_zero (fun e => ready.2 (h.trans (congrArg some e)))
    obtain ⟨he, hr, _⟩ := T_entropy_step_compliant cfg initEntropyState r.mem
      r.readable r.writable ok ready.1 chunk
    exact ⟨_, r, _, _, _, .init, rfl, ⟨rfl, rfl, by decide⟩, ready, by decide, congrArg some he,
      (T_entropy_response_bounds_and_consumer_sound hr).1⟩

/-- An unavailable source cannot make progress vacuous and still be certified. -/
theorem entropy_certified_iff (cfg : EntropyConfig) (strict : cfg.policy = .oasisStrict) :
    DeviceLaws (entropyContract cfg) (entropyModel cfg) ↔ entropyReady cfg := by
  constructor
  · intro L
    obtain ⟨_, _, _, _, _, _, _, _, ready, _⟩ := L.witnesses EntropyOp.fill
    exact ready
  · exact entropy_certified cfg strict

theorem entropy_default_certified :
    DeviceLaws (entropyContract {}) (entropyModel {}) :=
  entropy_certified {} rfl (by unfold entropyReady; decide)

/-- The standard Entropy wrapper is definitionally the generic bridge.
No new reasoning about queues or lifecycle actions is needed here. -/
theorem entropy_pci_trace (e : EntropyConfig) (strict : e.policy = .oasisStrict)
    (ready : entropyReady e) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (mem : ByteMem) (acts : List PciDeviceAction) (hc : DeviceProfilePciConfigProp entropyProfile cfg) :
    let ds := (runEntropyPciTrace e cfg pol (initEntropyPciState e cfg mem) acts).1
    PciDeviceInv (entropyProtocol e) cfg ds ∧ entropyInv ds.devState :=
  (entropy_certified e strict ready).pci_trace cfg pol mem acts hc

theorem entropy_mmio_trace (e : EntropyConfig) (strict : e.policy = .oasisStrict)
    (ready : entropyReady e) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (mem : ByteMem) (acts : List MmioDeviceAction) (hc : DeviceProfileMmioConfigProp entropyProfile cfg) :
    let ds := (runEntropyMmioTrace e cfg pol (initEntropyMmioState e cfg mem) acts).1
    MmioDeviceInv (entropyProtocol e) cfg ds ∧ entropyInv ds.devState :=
  (entropy_certified e strict ready).mmio_trace cfg pol mem acts hc

/-! ## Regression checks -/

/-- With capacity 2, the default model fills both bytes, but the contract also
permits a different one-byte response. The driver must handle that reply. -/
theorem entropy_partial_reply :
    let r : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0x2000, 2⟩]⟩
    entropyTargetFillLen {} (totalRangeBytes r.writable) = 2 ∧
    EntropyDeviceResponseValid r.writable [0x42] 1 ∧ entropyAccepts r [0x42] 1 := by
  intro r
  have hv : entropyValid r := ⟨rfl, rfl, by decide⟩
  have hb : EntropyDeviceResponseValid r.writable [0x42] 1 :=
    ⟨by decide, by decide, by decide, rfl⟩
  exact ⟨rfl, hb, entropy_default_certified.compatible initEntropyState r [0x42] 1
    entropy_default_certified.init hv (by decide) hb⟩

/-- Overlapping addresses invalidate byte-for-byte readback, even when both
wire checks pass. This is why compatibility requires Nodup separately. -/
theorem entropy_alias_counterexample :
    let x := execEntropyExplicitFill .oasisStrict (fun _ => 0) []
      [⟨7, 1⟩, ⟨7, 1⟩] [1, 2] 2
    x.error = none ∧ x.received = [2, 2] ∧ x.received ≠ [1, 2] := by decide

theorem entropy_zero_capacity (w : List GuestRange) (h : totalRangeBytes w = 0) :
    ¬ ∃ bs n, EntropyDeviceResponseValid w bs n := by
  rintro ⟨bs, n, hr⟩
  exact T_entropy_AMB_ENT_02_zero_writable_cap_unsatisfiable.1 w bs n h hr

/-- A strict source with no bytes is safe on faults but fails non-vacuity. -/
theorem entropy_unavailable_not_certified :
    let cfg : EntropyConfig := { pool := [] }
    ¬ DeviceLaws (entropyContract cfg) (entropyModel cfg) := by
  intro cfg
  rw [entropy_certified_iff cfg rfl]
  exact fun h => h.1 rfl

end LeanVirtio.Device

end
