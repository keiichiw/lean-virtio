/-
Copyright 2026 Google LLC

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

/-
# Mandatory Device-Type Proof Contract & Universal Derived Theorems (§2.1–§2.8, §3.1, §3.4, §4.1, §4.2, §5, §6)

Defines the Lean-enforced proof obligation contract (`VirtioDeviceInvariants` + `VirtioDeviceLawful`)
that EVERY concrete OASIS VIRTIO 1.4 Chapter 5 device type under `LeanVirtio/Spec/Device/<Dev>/`
MUST satisfy, and derives the full suite of universal transport-bridged safety theorems once for all
conforming devices:

1. **Mandatory Proof Obligations (`VirtioDeviceLawful d inv`)**:
   - Group 1 (Static Profile & Identity): non-reserved Device ID, queue count bounds,
     device-specific feature bits strictly within §2.2 slots (`0..23 ∪ 50..127`),
     feature dependency validity, zero-config-space coherence, and `protocol.profile` agreement
   - Group 2 (Declarative ↔ Executable Config Equivalences): `configValid_iff`, `transportConfigCompat_iff`
   - Group 3 (State Invariant & Lifecycle Preservation): `initState_inv`, `onReset_preserves_inv`,
     `onReset_idempotent`, `onQueueReset_preserves_inv`, `onFeaturesLocked_sound`,
     `handleChain_preserves_inv`, `handleChain_oob_queue_faults`
   - Group 4 (Config-Space & Queue-Narrowing Hook Safety): `initConfigBytes_length`,
     `onConfigWrite_preserves_inv`, `onConfigWrite_suspended_not_handled` (§3.4.1),
     `onConfigWrite_empty_config_not_handled` (§2.5), `onFeaturesLockedQueues_sound`
   - Group 5 (Constructive Non-Vacuity & Dual-Polarity Reachability): `pci_config_inhabited`,
     `mmio_config_inhabited`, `chain_completion_inhabited`, `chain_fault_inhabited`

2. **Universal Derived Theorems (inherited automatically by every lawful device)**:
   - `VirtioDeviceSpec.{offeredFeaturesValid_iff, acceptedFeaturesValid_iff, pciConfigValid_iff, mmioConfigValid_iff}`
   - `T_virtioDevice_identity_and_feature_isolation` & `T_virtioDevice_config_consequences`
   - `T_virtioDevice_chain_safety_and_framing`
   - `initVirtioPciState_inv`, `stepVirtioPci_preserves_inv`, `T_virtioDevice_pci_trace_preserves_inv`
   - `initVirtioMmioState_inv`, `stepVirtioMmio_preserves_inv`, `T_virtioDevice_mmio_trace_preserves_inv`
   - `T_virtioDevice_pci_step_writes_confined_to_ram`, `T_virtioDevice_pci_trace_writes_confined_to_ram`
   - `T_virtioDevice_mmio_step_writes_confined_to_ram`, `T_virtioDevice_mmio_trace_writes_confined_to_ram`
   - `T_virtioDevice_pci_reset_sound`, `T_virtioDevice_mmio_reset_sound`
   - `T_virtioDevice_pci_ring_reset_isolates_siblings`, `T_virtioDevice_mmio_ring_reset_isolates_siblings`
   - `T_virtioDevice_pci_pre_driver_ok_blocked`, `T_virtioDevice_mmio_pre_driver_ok_blocked`
   - `T_virtioDevice_pci_config_write_suspended_rejected`, `T_virtioDevice_mmio_config_write_suspended_rejected`
   - `T_virtioDevice_pci_zero_config_space_invariant`, `T_virtioDevice_mmio_zero_config_space_invariant`
   - `T_virtioDevice_pci_features_ok_locks_and_narrows`, `T_virtioDevice_mmio_features_ok_locks_and_narrows`
-/

module

public import LeanVirtio.Spec.Device.Interface
public import LeanVirtio.Proofs.Device.Runtime
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Mandatory Device-Type Proof Obligation Contract (`VirtioDeviceInvariants`, `VirtioDeviceLawful`) -/

/-- Declarative configuration predicates and inductive state invariants supplied by a concrete
    Chapter 5 device type alongside its `VirtioDeviceSpec` (§5). -/
structure VirtioDeviceInvariants {Cfg St : Type} (d : VirtioDeviceSpec Cfg St) where
  /-- Independent declarative validity predicate for static device configuration `Cfg` (§5). -/
  ConfigValid           : Cfg → Prop
  /-- Independent declarative compatibility predicate coupling `Cfg` with transport
      `(offeredFeatures, queueMaxSizes, configSpaceSize)` (§2.2, §2.5, §5). -/
  TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop
  /-- Inductive device-internal state invariant preserved across all lifecycle and queue steps (§5). -/
  StateInv              : Cfg → St → Prop
  /-- Post-`FEATURES_OK` invariant relating locked `driverFeatures` to dynamic device state `St` (§3.1.1, §5). -/
  FeaturesLockedInv     : Cfg → Nat → St → Prop := fun _ _ _ => True

/-- Mandatory machine-checked proof obligations for every OASIS VIRTIO 1.4 Chapter 5 device type
    implementing `d : VirtioDeviceSpec Cfg St` (§2.1, §2.2, §2.4, §2.5, §2.6, §2.7, §2.8, §3.1,
    §3.4, §4.1, §4.2, §5, §6).

    Every concrete device under `LeanVirtio/Spec/Device/<Dev>/` MUST prove an unconditional
    `theorem T_<dev>_device_lawful : VirtioDeviceLawful <devSpec> <devInv>` with zero `sorry`
    and standard Lean axioms only (enforced by `tools/lint/spec_structure.py` Rule S4e). -/
structure VirtioDeviceLawful {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (inv : VirtioDeviceInvariants d) : Prop where
  -- Group 1: Static Profile & OASIS Identity Well-Formedness (§2.2, §2.5, §4.1.2, §5, §6)
  /-- §5, §4.1.2, §4.2.2: Device ID MUST NOT be the reserved placeholder ID `0`. -/
  valid_device_id :
    d.profile.deviceId ≠ VIRTIO_DEV_ID_RESERVED
  /-- §2.6, §5: Every Chapter 5 device exposes at least 1 required virtqueue, bounded by `U16_MOD`,
      with `minQueues ≤ maxQ ≤ U16_MOD` whenever `maxQueues = some maxQ`. -/
  valid_queue_bounds :
    0 < d.profile.minQueues ∧
    d.profile.minQueues ≤ U16_MOD ∧
    (∀ maxQ, d.profile.maxQueues = some maxQ → d.profile.minQueues ≤ maxQ ∧ maxQ ≤ U16_MOD)
  /-- §2.2: Every device-specific feature bit declared in `definedDeviceFeatures` MUST lie strictly
      inside §2.2 device-specific bit slots `0..23` or `50..127` (never colliding with §6 reserved bits). -/
  defined_features_in_device_slots :
    (d.profile.definedDeviceFeatures &&& deviceSpecificFeatureSlotMask) =
      d.profile.definedDeviceFeatures
  /-- §2.2: Every feature dependency `(reqBit, depBit)` in `deviceFeatureDeps` MUST reference
      feature bits permitted by `d.profile.allowedFeaturesMask .pci true`. -/
  feature_deps_in_allowed_slots :
    ∀ dep ∈ d.profile.deviceFeatureDeps,
      (d.profile.allowedFeaturesMask .pci true).testBit dep.1 = true ∧
      (d.profile.allowedFeaturesMask .pci true).testBit dep.2 = true
  /-- §2.5: A device declaring `hasConfigSpace = false` MUST have `minConfigSpaceSize = 0`. -/
  config_space_profile_coherent :
    d.profile.hasConfigSpace = false → d.profile.minConfigSpaceSize = 0
  /-- Every dynamic `DeviceProtocol` constructed for `cfg` MUST advertise the static `d.profile`. -/
  protocol_profile_eq :
    ∀ cfg, (d.protocol cfg).profile = d.profile

  -- Group 2: Executable ↔ Declarative Configuration Equivalences (§2.2, §2.5, §5)
  /-- Bidirectional `exec ↔ decl` equivalence for device-specific static config validation. -/
  configValid_iff :
    ∀ cfg, d.configValid cfg = true ↔ inv.ConfigValid cfg
  /-- Bidirectional `exec ↔ decl` equivalence for device-to-transport compatibility. -/
  transportConfigCompat_iff :
    ∀ cfg offered queueMaxSizes configSpaceSize,
      d.transportConfigCompat cfg offered queueMaxSizes configSpaceSize = true ↔
        inv.TransportConfigCompat cfg offered queueMaxSizes configSpaceSize

  -- Group 3: Lifecycle & Protocol State Invariant Preservation (§2.1, §2.4, §2.6.1, §3.1.1, §5)
  /-- Initial post-reset state satisfies `inv.StateInv`. -/
  initState_inv :
    ∀ cfg, inv.ConfigValid cfg → inv.StateInv cfg (d.protocol cfg).initState
  /-- Full device reset (`Status = 0`, §2.4) preserves `inv.StateInv`. -/
  onReset_preserves_inv :
    ∀ cfg st, inv.ConfigValid cfg → inv.StateInv cfg st →
      inv.StateInv cfg ((d.protocol cfg).onReset st)
  /-- Full device reset (§2.4) is idempotent: resetting twice equals resetting once. -/
  onReset_idempotent :
    ∀ cfg st, (d.protocol cfg).onReset ((d.protocol cfg).onReset st) = (d.protocol cfg).onReset st
  /-- Per-queue reset (`VIRTIO_F_RING_RESET`, §2.6.1) preserves `inv.StateInv` and `inv.FeaturesLockedInv`. -/
  onQueueReset_preserves_inv :
    ∀ cfg qIdx st, inv.ConfigValid cfg → inv.StateInv cfg st →
      inv.StateInv cfg ((d.protocol cfg).onQueueReset qIdx st) ∧
      (∀ df, inv.FeaturesLockedInv cfg df st →
        inv.FeaturesLockedInv cfg df ((d.protocol cfg).onQueueReset qIdx st))
  /-- Feature commitment at `FEATURES_OK` (§3.1.1) preserves `inv.StateInv` and establishes
      `inv.FeaturesLockedInv`. -/
  onFeaturesLocked_sound :
    ∀ cfg df st, inv.ConfigValid cfg → inv.StateInv cfg st →
      inv.StateInv cfg ((d.protocol cfg).onFeaturesLocked df st) ∧
      inv.FeaturesLockedInv cfg df ((d.protocol cfg).onFeaturesLocked df st)
  /-- Chain execution (`handleChain`, §2.7, §2.8, §5) preserves `inv.StateInv` and
      `inv.FeaturesLockedInv` across BOTH `.complete` and `.fault` outcomes. -/
  handleChain_preserves_inv :
    ∀ cfg st qIdx reqBytes hasR hasW wCap,
      inv.ConfigValid cfg → inv.StateInv cfg st →
      match (d.protocol cfg).handleChain st qIdx reqBytes hasR hasW wCap with
      | .complete st' _ =>
        inv.StateInv cfg st' ∧ (∀ df, inv.FeaturesLockedInv cfg df st → inv.FeaturesLockedInv cfg df st')
      | .fault st' _ =>
        inv.StateInv cfg st' ∧ (∀ df, inv.FeaturesLockedInv cfg df st → inv.FeaturesLockedInv cfg df st')
  /-- §5, §2.6: Whenever `maxQueues = some maxQ`, any out-of-range queue index `qIdx ≥ maxQ` MUST fault. -/
  handleChain_oob_queue_faults :
    ∀ cfg st maxQ qIdx reqBytes hasR hasW wCap,
      d.profile.maxQueues = some maxQ → maxQ ≤ qIdx →
      ∃ st' reason, (d.protocol cfg).handleChain st qIdx reqBytes hasR hasW wCap = .fault st' reason

  -- Group 4: Config-Space & Queue-Narrowing Hook Safety (§2.5, §2.6, §3.1.1, §3.4.1)
  /-- §2.4, §2.5: `initConfigBytes` produces an image of exact length `sz` for every valid
      config-space size permitted by the device profile. -/
  initConfigBytes_length :
    ∀ cfg sz, inv.ConfigValid cfg →
      d.profile.minConfigSpaceSize ≤ sz →
      (d.profile.hasConfigSpace = true ∨ sz = 0) →
      (d.initConfigBytes cfg sz).length = sz
  /-- §2.5, §5: Any `.handled` driver config-space write preserves `inv.StateInv`,
      `inv.FeaturesLockedInv` for the active `driverFeatures`, and exact `configSpace.bytes.length`. -/
  onConfigWrite_preserves_inv :
    ∀ cfg offered df status cs st cfgOff width val st' newBytes?,
      inv.ConfigValid cfg → inv.StateInv cfg st →
      d.onConfigWrite cfg offered df status cs st cfgOff width val = .handled st' newBytes? →
      inv.StateInv cfg st' ∧
      (inv.FeaturesLockedInv cfg df st → inv.FeaturesLockedInv cfg df st') ∧
      (∀ bs, newBytes? = some bs → bs.length = cs.bytes.length)
  /-- §3.4.1: While `VIRTIO_STATUS_SUSPEND` is set, driver config-space writes MUST NOT succeed
      via `.handled` (must reject or delegate to suspended transport rejection). -/
  onConfigWrite_suspended_not_handled :
    ∀ cfg offered df status cs st cfgOff width val,
      statusHasBit status VIRTIO_STATUS_SUSPEND = true →
      ∀ st' newBytes?,
        d.onConfigWrite cfg offered df status cs st cfgOff width val ≠ .handled st' newBytes?
  /-- §2.5: On a zero-byte config space (`hasConfigSpace = false` or `cs.bytes = []`), driver
      config-space writes MUST NOT succeed via `.handled`. -/
  onConfigWrite_empty_config_not_handled :
    ∀ cfg offered df status cs st cfgOff width val,
      (d.profile.hasConfigSpace = false ∨ cs.bytes = []) →
      ∀ st' newBytes?,
        d.onConfigWrite cfg offered df status cs st cfgOff width val ≠ .handled st' newBytes?
  /-- §3.1.1, §2.6: Post-`FEATURES_OK` queue narrowing preserves the queue-table length and never
      modifies any slot's `enabled` bit (so disabled slots remain disabled prior to `DRIVER_OK`). -/
  onFeaturesLockedQueues_sound :
    ∀ (cfg : Cfg) (df : Nat) (qs : List QueueSlotConfig),
      (d.onFeaturesLockedQueues cfg df qs).length = qs.length ∧
      (∀ (i : Nat) (q' : QueueSlotConfig),
        (d.onFeaturesLockedQueues cfg df qs)[i]? = some q' →
        ∃ q : QueueSlotConfig, qs[i]? = some q ∧ q'.enabled = q.enabled)

  -- Group 5: Constructive Non-Vacuity & Dual-Polarity Reachability (§4.1, §4.2, §5)
  /-- Non-vacuity (PCI): there exists a valid `(cfg, pciCfg)` pair accepted by `d.pciConfigValid`. -/
  pci_config_inhabited :
    ∃ cfg pciCfg, inv.ConfigValid cfg ∧ d.pciConfigValid cfg pciCfg = true
  /-- Non-vacuity (MMIO): there exists a valid `(cfg, mmioCfg)` pair accepted by `d.mmioConfigValid`. -/
  mmio_config_inhabited :
    ∃ cfg mmioCfg, inv.ConfigValid cfg ∧ d.mmioConfigValid cfg mmioCfg = true
  /-- Positive protocol reachability: there exists a valid reachable state and descriptor chain
      that completes cleanly via `execVirtioChain`. -/
  chain_completion_inhabited :
    ∃ cfg st mem qIdx readable writable st' mem' usedLen,
      inv.ConfigValid cfg ∧ inv.StateInv cfg st ∧
      execVirtioChain d cfg st mem qIdx readable writable = .completed st' mem' usedLen
  /-- Negative protocol reachability: there exists a valid reachable state and malformed/invalid
      descriptor chain that faults cleanly via `execVirtioChain`. -/
  chain_fault_inhabited :
    ∃ cfg st mem qIdx readable writable st' mem' reason,
      inv.ConfigValid cfg ∧ inv.StateInv cfg st ∧
      execVirtioChain d cfg st mem qIdx readable writable = .faulted st' mem' reason

/-! ## 2. Bidirectional `*_iff` Configuration & Feature Equivalences (§2.2, §2.5, §4.1, §4.2, §5) -/

/-- `exec ↔ decl` equivalence for `VirtioDeviceSpec.offeredFeaturesValid` (§2.2.2, §6.2). -/
theorem VirtioDeviceSpec.offeredFeaturesValid_iff {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (kind : TransportKind) (offered : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) :
    d.offeredFeaturesValid kind offered extraDeps sriovCap = true ↔
      DeviceProfileOfferedFeaturesProp d.profile kind offered extraDeps sriovCap :=
  DeviceProfile.offeredFeaturesValid_iff d.profile kind offered extraDeps sriovCap

/-- `exec ↔ decl` equivalence for `VirtioDeviceSpec.acceptedFeaturesValid` (§2.2.1, §6.1). -/
theorem VirtioDeviceSpec.acceptedFeaturesValid_iff {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (kind : TransportKind) (offered accepted : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) :
    d.acceptedFeaturesValid kind offered accepted extraDeps sriovCap = true ↔
      DeviceProfileAcceptedFeaturesProp d.profile kind offered accepted extraDeps sriovCap :=
  DeviceProfile.acceptedFeaturesValid_iff d.profile kind offered accepted extraDeps sriovCap

/-- `exec ↔ decl` equivalence for `VirtioDeviceSpec.pciConfigValid` (§4.1, §5). -/
theorem VirtioDeviceSpec.pciConfigValid_iff {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) :
    d.pciConfigValid cfg pciCfg = true ↔
      VirtioDevicePciConfigProp d inv.ConfigValid inv.TransportConfigCompat cfg pciCfg := by
  unfold VirtioDeviceSpec.pciConfigValid
  simp only [Bool.and_eq_true, hLaw.configValid_iff, DeviceProfile.pciConfigValid_iff,
    hLaw.transportConfigCompat_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- `exec ↔ decl` equivalence for `VirtioDeviceSpec.mmioConfigValid` (§4.2, §5). -/
theorem VirtioDeviceSpec.mmioConfigValid_iff {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) :
    d.mmioConfigValid cfg mmioCfg = true ↔
      VirtioDeviceMmioConfigProp d inv.ConfigValid inv.TransportConfigCompat cfg mmioCfg := by
  unfold VirtioDeviceSpec.mmioConfigValid
  simp only [Bool.and_eq_true, hLaw.configValid_iff, DeviceProfile.mmioConfigValid_iff,
    hLaw.transportConfigCompat_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-! ## 3. Universal Static Identity, Feature-Bit Isolation & Chain Safety Theorems (§2.2, §2.7, §4.1, §5, §6) -/

private theorem transportReservedFeaturesMask_no_device_slot
    (kind : TransportKind) (sriovCap : Bool) (b : Nat)
    (hDev : b < 24 ∨ (50 ≤ b ∧ b < 128)) :
    (transportReservedFeaturesMask kind sriovCap).testBit b = false := by
  have hLt44 : transportReservedFeaturesMask kind sriovCap < 2 ^ 44 := by
    cases kind <;> cases sriovCap <;> decide
  rcases hDev with hLow | ⟨hHiLo, _⟩
  · have hDiv : transportReservedFeaturesMask kind sriovCap % (2 ^ 24) = 0 := by
      cases kind <;> cases sriovCap <;> decide
    have hModBit := congrArg (fun n => n.testBit b) hDiv
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit] at hModBit
    simpa [hLow] using hModBit
  · have hPow : 2 ^ 44 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (by omega)

/-- **Universal Device Identity & Feature-Bit Isolation Theorem (§2.2, §4.1.2, §5, §6)**:
    For EVERY lawful VirtIO Chapter 5 device:
    1. Modern PCI Device ID strictly exceeds `0x1040` (`PCI_MODERN_DEVICE_ID_BASE`) and Vendor ID is `0x1AF4`.
    2. Every valid offered/accepted feature mask sets `VIRTIO_F_VERSION_1`.
    3. Every undefined device-specific bit `b ∈ [0..23] ∪ [50..127]` (not in `definedDeviceFeatures`)
       is strictly `false` in EVERY valid offered and accepted mask.
    4. On MMIO, PCI-only reserved bits (`VIRTIO_F_SR_IOV`, `VIRTIO_F_NOTIF_CONFIG_DATA`,
       `VIRTIO_F_ADMIN_VQ`) are strictly `false`; on PCI without `sriovCap`, `VIRTIO_F_SR_IOV` is `false`. -/
theorem T_virtioDevice_identity_and_feature_isolation {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv) :
    PCI_MODERN_DEVICE_ID_BASE < pciModernDeviceId d.profile.deviceId ∧
    PCI_VENDOR_ID_VIRTIO = 0x1AF4 ∧
    (∀ kind offered accepted extraDeps sriovCap,
      DeviceProfileOfferedFeaturesProp d.profile kind offered extraDeps sriovCap →
      DeviceProfileAcceptedFeaturesProp d.profile kind offered accepted extraDeps sriovCap →
      hasFeatureBit offered VIRTIO_F_VERSION_1 = true ∧
      hasFeatureBit accepted VIRTIO_F_VERSION_1 = true ∧
      (∀ b, (b < 24 ∨ (50 ≤ b ∧ b < 128)) →
        d.profile.definedDeviceFeatures.testBit b = false →
        hasFeatureBit offered b = false ∧ hasFeatureBit accepted b = false)) ∧
    (∀ offeredMmio acceptedMmio offeredPciNoSriov extraDeps,
      DeviceProfileOfferedFeaturesProp d.profile .mmio offeredMmio extraDeps false →
      DeviceProfileAcceptedFeaturesProp d.profile .mmio offeredMmio acceptedMmio extraDeps false →
      DeviceProfileOfferedFeaturesProp d.profile .pci offeredPciNoSriov extraDeps false →
      hasFeatureBit offeredMmio VIRTIO_F_SR_IOV = false ∧
      hasFeatureBit offeredMmio VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
      hasFeatureBit offeredMmio VIRTIO_F_ADMIN_VQ = false ∧
      hasFeatureBit acceptedMmio VIRTIO_F_SR_IOV = false ∧
      hasFeatureBit acceptedMmio VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
      hasFeatureBit acceptedMmio VIRTIO_F_ADMIN_VQ = false ∧
      hasFeatureBit offeredPciNoSriov VIRTIO_F_SR_IOV = false) := by
  have hPosId : 0 < d.profile.deviceId := by
    have hNe : d.profile.deviceId ≠ 0 := hLaw.valid_device_id
    omega
  have hDropMask : ∀ {m kind sriovCap bit},
      (m &&& d.profile.allowedFeaturesMask kind sriovCap) = m →
      (d.profile.allowedFeaturesMask kind sriovCap).testBit bit = false →
      hasFeatureBit m bit = false := by
    intro m kind sriovCap bit hSub hMaskF
    cases hB : hasFeatureBit m bit with
    | false => rfl
    | true =>
      have hT := nat_and_subset_testBit hSub bit ((hasFeatureBit_iff_testBit m bit).mp hB)
      rw [hMaskF] at hT
      exact Bool.noConfusion hT
  have hPciOnlyBitF : ∀ {kind sriovCap bit},
      (transportReservedFeaturesMask kind sriovCap).testBit bit = false →
      deviceSpecificFeatureSlotMask.testBit bit = false →
      (d.profile.allowedFeaturesMask kind sriovCap).testBit bit = false := by
    intro kind sriovCap bit hResF hSlotF
    unfold DeviceProfile.allowedFeaturesMask
    simp [Nat.testBit_or, Nat.testBit_and, hResF, hSlotF]
  refine ⟨by unfold pciModernDeviceId PCI_MODERN_DEVICE_ID_BASE; omega, rfl, ?_, ?_⟩
  · intro kind offered accepted extraDeps sriovCap hOff hAcc
    refine ⟨hOff.offers_version_1, hAcc.accepts_version_1, ?_⟩
    intro b hb hUndef
    have hAllowF : (d.profile.allowedFeaturesMask kind sriovCap).testBit b = false := by
      unfold DeviceProfile.allowedFeaturesMask
      simp [Nat.testBit_or, Nat.testBit_and, hUndef,
        transportReservedFeaturesMask_no_device_slot kind sriovCap b hb]
    exact ⟨hDropMask hOff.profile_allowed hAllowF, hDropMask hAcc.profile_allowed hAllowF⟩
  · intro offeredMmio acceptedMmio offeredPciNoSriov extraDeps hMO hMA hPN
    exact
      ⟨hDropMask hMO.profile_allowed (hPciOnlyBitF (by decide) (by decide)),
       hDropMask hMO.profile_allowed (hPciOnlyBitF (by decide) (by decide)),
       hDropMask hMO.profile_allowed (hPciOnlyBitF (by decide) (by decide)),
       hDropMask hMA.profile_allowed (hPciOnlyBitF (by decide) (by decide)),
       hDropMask hMA.profile_allowed (hPciOnlyBitF (by decide) (by decide)),
       hDropMask hMA.profile_allowed (hPciOnlyBitF (by decide) (by decide)),
       hDropMask hPN.profile_allowed (hPciOnlyBitF (by decide) (by decide))⟩

/-- **Universal Configuration Consequences Theorem (§2.2, §2.5, §4.1, §4.2, §5)**:
    Any valid PCI and MMIO configuration pair for a lawful device automatically satisfies
    non-placeholder MMIO Device ID, transport-level offered-feature validity, and zero
    configuration-space sizing whenever `hasConfigSpace = false`. -/
theorem T_virtioDevice_config_consequences {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} {mmioCfg : MmioDeviceConfig}
    (hPci : d.pciConfigValid cfg pciCfg = true)
    (hMmio : d.mmioConfigValid cfg mmioCfg = true) :
    inv.ConfigValid cfg ∧
    PCI_MODERN_DEVICE_ID_BASE < pciModernDeviceId d.profile.deviceId ∧
    mmioCfg.deviceId = d.profile.deviceId ∧
    mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧
    DeviceOfferedFeaturesProp .pci pciCfg.offeredFeatures
      (d.profile.deviceFeatureDeps ++ pciCfg.featureDeps) pciCfg.sriovCap ∧
    DeviceOfferedFeaturesProp .mmio mmioCfg.offeredFeatures
      (d.profile.deviceFeatureDeps ++ mmioCfg.featureDeps) false ∧
    (d.profile.hasConfigSpace = false → pciCfg.configSpaceSize = 0 ∧ mmioCfg.configSpaceSize = 0) := by
  have hP := (VirtioDeviceSpec.pciConfigValid_iff hLaw cfg pciCfg).mp hPci
  have hM := (VirtioDeviceSpec.mmioConfigValid_iff hLaw cfg mmioCfg).mp hMmio
  have hC := DeviceProfile.config_consequences hP.profile_pci_ok hM.profile_mmio_ok
  exact ⟨hP.config_valid, hC.1, hM.profile_mmio_ok.device_id_match, hC.2.2.1,
    hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2⟩

/-- **Universal Chain Safety, State Invariant & Framing-Independence Theorem (§2.7.4, §2.7.5, §2.7.8, §5)**:
    For EVERY lawful VirtIO device, `execVirtioChain`:
    1. Never modifies guest memory on `.faulted`
    2. Guarantees `ConsumerUsedLenSound` and spatial write confinement to `(flatRanges writable).take usedLen` on `.completed`
    3. Preserves disjoint readable buffers across both `.completed` and `.faulted`
    4. Preserves `inv.StateInv` across both `.completed` and `.faulted`
    5. Satisfies full two-sided scatter-gather framing independence (`FramingEquiv`). -/
theorem T_virtioDevice_chain_safety_and_framing {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (st : St) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange) :
    (∀ st' mem' reason,
      execVirtioChain d cfg st mem qIdx readable writable = .faulted st' mem' reason →
      mem' = mem) ∧
    (∀ st' mem' usedLen,
      execVirtioChain d cfg st mem qIdx readable writable = .completed st' mem' usedLen →
      (∃ respBytes, ConsumerUsedLenSound writable respBytes usedLen ∧
        mem' = writeConsumerStream mem writable respBytes) ∧
      (∀ a, a ∉ (flatRanges writable).take usedLen → mem' a = mem a) ∧
      (∀ a, a ∉ flatRanges writable → mem' a = mem a)) ∧
    ((∀ r ∈ readable, ∀ w ∈ writable, GuestRange.disjoint r w) →
      match execVirtioChain d cfg st mem qIdx readable writable with
      | .completed _ mem' _ => readByteStream mem' readable = readByteStream mem readable
      | .faulted _ mem' _   => readByteStream mem' readable = readByteStream mem readable) ∧
    (inv.ConfigValid cfg → inv.StateInv cfg st →
      match execVirtioChain d cfg st mem qIdx readable writable with
      | .completed st' _ _ => inv.StateInv cfg st'
      | .faulted st' _ _   => inv.StateInv cfg st') ∧
    (∀ r2 w2,
      readable.isEmpty = r2.isEmpty → writable.isEmpty = w2.isEmpty →
      FramingEquiv readable r2 → FramingEquiv writable w2 →
      execVirtioChain d cfg st mem qIdx readable writable =
        execVirtioChain d cfg st mem qIdx r2 w2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st' mem' reason hF
    exact execDeviceProtocolChain_fault_preserves_mem (d.protocol cfg) st st' mem mem' qIdx readable writable reason hF
  · intro st' mem' usedLen hC
    rcases execDeviceProtocolChain_usedLen_sound (d.protocol cfg) st st' mem mem' qIdx readable writable usedLen hC with
      ⟨resp, _, hSound, hMem⟩
    have hConf := execDeviceProtocolChain_writes_confined (d.protocol cfg) st st' mem mem' qIdx readable writable usedLen hC
    exact ⟨⟨resp, hSound, hMem⟩, hConf.1, hConf.2⟩
  · intro hDisj
    exact execDeviceProtocolChain_preserves_readable (d.protocol cfg) st mem qIdx readable writable hDisj
  · intro hCfg hSt
    have hPres := hLaw.handleChain_preserves_inv cfg st qIdx (readByteStream mem readable)
      (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) hCfg hSt
    unfold execVirtioChain execDeviceProtocolChain; dsimp only
    cases hH : (d.protocol cfg).handleChain st qIdx (readByteStream mem readable)
        (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) with
    | fault st' reason =>
      rw [hH] at hPres; exact hPres.1
    | complete st' resp =>
      rw [hH] at hPres
      dsimp only
      by_cases h1 : resp.length > totalRangeBytes writable
      · simp only [h1, ↓reduceIte]; exact hSt
      · simp only [h1, ↓reduceIte]
        by_cases h2 : resp.length ≥ U32_MOD
        · simp only [h2, ↓reduceIte]; exact hSt
        · simp only [h2, ↓reduceIte]; exact hPres.1
  · intro r2 w2 hRE hWE hR hW
    exact execDeviceProtocolChain_full_framing_independent (d.protocol cfg) st mem qIdx readable r2 writable w2 hRE hWE hR hW

/-! ## 4. Full End-to-End Inductive PCI & MMIO Device Invariants (`VirtioPciInv`, `VirtioMmioInv`) -/

/-- Full end-to-end inductive invariant for ANY bridged PCI VirtIO 1.4 device satisfying
    `VirtioDeviceLawful d inv` (§2.1, §2.2, §2.4, §2.5, §2.6, §2.7, §2.8, §4.1, §5):
    couples static device & PCI config validity, `PciDeviceInv`, device `StateInv`,
    config-space minimum-length & pending-staging preservation, zero-config-space emptiness,
    and post-`FEATURES_OK` `FeaturesLockedInv`. -/
@[expose] def VirtioPciInv {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (inv : VirtioDeviceInvariants d)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (ds : PciDeviceState St) : Prop :=
  inv.ConfigValid cfg ∧
  d.pciConfigValid cfg pciCfg = true ∧
  PciDeviceInv (d.protocol cfg) pciCfg ds ∧
  inv.StateInv cfg ds.devState ∧
  d.profile.minConfigSpaceSize ≤ ds.bridged.transport.configSpace.bytes.length ∧
  (∀ pcs, ds.bridged.transport.pendingConfigSpace = some pcs →
    d.profile.minConfigSpaceSize ≤ pcs.bytes.length) ∧
  (d.profile.hasConfigSpace = false →
    ds.bridged.transport.configSpace = { bytes := [], generation := 0 } ∧
    ds.bridged.transport.pendingConfigSpace = none) ∧
  (ds.bridged.transport.featuresLocked = true →
    inv.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds.devState)

/-- Full end-to-end inductive invariant for ANY bridged MMIO VirtIO 1.4 device satisfying
    `VirtioDeviceLawful d inv` (§2.1, §2.2, §2.4, §2.5, §2.6, §2.7, §2.8, §4.2, §5). -/
@[expose] def VirtioMmioInv {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (inv : VirtioDeviceInvariants d)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (ds : MmioDeviceState St) : Prop :=
  inv.ConfigValid cfg ∧
  d.mmioConfigValid cfg mmioCfg = true ∧
  MmioDeviceInv (d.protocol cfg) mmioCfg ds ∧
  inv.StateInv cfg ds.devState ∧
  d.profile.minConfigSpaceSize ≤ ds.bridged.transport.configSpace.bytes.length ∧
  (∀ pcs, ds.bridged.transport.pendingConfigSpace = some pcs →
    d.profile.minConfigSpaceSize ≤ pcs.bytes.length) ∧
  (d.profile.hasConfigSpace = false →
    ds.bridged.transport.configSpace = { bytes := [], generation := 0 } ∧
    ds.bridged.transport.pendingConfigSpace = none) ∧
  (ds.bridged.transport.featuresLocked = true →
    inv.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds.devState)

/-! ### Generic Config-Space Length, Emptiness, Feature-Lock, & Queue-Narrowing Helper Lemmas -/

private theorem configSpace_writeBytesAt_length
    (bs vals : List UInt8) (offset : Nat) (hIn : offset + vals.length ≤ bs.length) :
    (ConfigSpaceState.writeBytesAt bs offset vals).length = bs.length := by
  simp only [ConfigSpaceState.writeBytesAt, List.length_append, List.length_take, List.length_drop]
  omega

private theorem configSpace_deviceUpdate?_length
    {cs cs' : ConfigSpaceState} {offset : Nat} {vals : List UInt8}
    (h : cs.deviceUpdate? offset vals = some cs') :
    cs'.bytes.length = cs.bytes.length := by
  unfold ConfigSpaceState.deviceUpdate? at h
  split at h
  · rename_i hIn; cases h
    exact configSpace_writeBytesAt_length cs.bytes vals offset hIn
  · cases h

private theorem configSpace_writeLE?_length
    {cs cs' : ConfigSpaceState} {offset width val : Nat}
    (h : cs.writeLE? offset width val = some cs') :
    cs'.bytes.length = cs.bytes.length := by
  unfold ConfigSpaceState.writeLE? at h
  split at h
  · cases h
  · rename_i hAcc
    have hAccT : cs.accessValid offset width = true := by
      cases hA : cs.accessValid offset width with
      | true => rfl
      | false => simp [hA] at hAcc
    unfold ConfigSpaceState.accessValid at hAccT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAccT
    have hIn : offset + width ≤ cs.bytes.length := hAccT.2
    dsimp only at h
    split at h
    · cases h
    · rename_i enc hEnc
      cases h
      have hEncLen : enc.length = width := by
        split at hEnc
        · cases hEnc; rfl
        · cases hEnc; rfl
        · cases hEnc; rfl
        · cases hEnc
      exact configSpace_writeBytesAt_length cs.bytes enc offset (by omega)

private theorem configSpace_accessValid_empty (gen offset width : Nat) :
    ConfigSpaceState.accessValid { bytes := [], generation := gen } offset width = false := by
  unfold ConfigSpaceState.accessValid
  by_cases h1 : width = 1
  · subst h1; simp
  · by_cases h2 : width = 2
    · subst h2; simp
    · by_cases h4 : width = 4
      · subst h4; simp
      · simp [h1, h2, h4]

private theorem configSpace_writeLE?_empty (gen offset width val : Nat) :
    ConfigSpaceState.writeLE? { bytes := [], generation := gen } offset width val = none := by
  simp [ConfigSpaceState.writeLE?, configSpace_accessValid_empty]

private theorem stepPci_preserves_cfgLen_and_pending
    (pciCfg : PciDeviceConfig) (st : PciState) (act : PciAction) (minLen : Nat)
    (hLen : minLen ≤ st.configSpace.bytes.length)
    (hPend : ∀ pcs, st.pendingConfigSpace = some pcs → minLen ≤ pcs.bytes.length) :
    minLen ≤ (stepPci pciCfg st act).state.configSpace.bytes.length ∧
    (∀ pcs, (stepPci pciCfg st act).state.pendingConfigSpace = some pcs →
      minLen ≤ pcs.bytes.length) := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).configSpace = s.configSpace ∧
      (deliverPciQueueIrq pciCfg s q).pendingConfigSpace = s.pendingConfigSpace := by
    intro s q; unfold deliverPciQueueIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hUpd_cs : ∀ (s : PciState) (q : Nat) (f : QueueSlotConfig → QueueSlotConfig),
      (updatePciQueue pciCfg s q f).configSpace = s.configSpace := by
    intro s q f; unfold updatePciQueue; split <;> (try split) <;> rfl
  have hUpd_p : ∀ (s : PciState) (q : Nat) (f : QueueSlotConfig → QueueSlotConfig),
      (updatePciQueue pciCfg s q f).pendingConfigSpace = s.pendingConfigSpace := by
    intro s q f; unfold updatePciQueue; split <;> (try split) <;> rfl
  cases act with
  | readCommon offset width =>
    unfold stepPci stepPciReadCommon; dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split)
  | readIsr => exact ⟨hLen, hPend⟩
  | notifyQueue _ _ =>
    unfold stepPci; dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split)
  | readDeviceConfig offset width =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases st.configSpace.readLE? offset width <;> exact ⟨hLen, hPend⟩
  | writeDeviceConfig offset width val =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases hW : st.configSpace.writeLE? offset width val with
      | none => exact ⟨hLen, hPend⟩
      | some cs' =>
        exact ⟨by dsimp only [PciStepOutcome.state]; rw [configSpace_writeLE?_length hW]; exact hLen, hPend⟩
  | deviceUpdateConfig offset newBytes =>
    unfold stepPci; dsimp only; split
    · cases hU : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
      | none => exact ⟨hLen, hPend⟩
      | some cs' =>
        refine ⟨hLen, ?_⟩
        intro pcs hEq; cases hEq
        rw [configSpace_deviceUpdate?_length hU]
        cases hP0 : st.pendingConfigSpace with
        | none => exact hLen
        | some p0 => exact hPend p0 hP0
    · cases hU : st.configSpace.deviceUpdate? offset newBytes with
      | none => dsimp only; exact ⟨hLen, hPend⟩
      | some cs' =>
        have hCsLen : minLen ≤ cs'.bytes.length := by
          rw [configSpace_deviceUpdate?_length hU]; exact hLen
        dsimp only; split
        · have hC := hDc { st with configSpace := cs' }
          exact ⟨by simpa [PciStepOutcome.state, hC.1] using hCsLen,
                 fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hC.2] using hp)⟩
        · exact ⟨hCsLen, hPend⟩
  | deviceSignalUsed qIdx =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => exact ⟨hLen, hPend⟩
      | some _ =>
        dsimp only; split
        · have hQ := hDq st qIdx
          exact ⟨by simpa [PciStepOutcome.state, hQ.1] using hLen,
                 fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hQ.2] using hp)⟩
        · exact ⟨hLen, hPend⟩
  | deviceSignalNeedsReset =>
    unfold stepPci; dsimp only; split
    · have hC := hDc ({ st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none })
      exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
             fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
    · exact ⟨hLen, fun pcs hp => by cases hp⟩
  | completeQueueReset qIdx =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => exact ⟨hLen, hPend⟩
      | some _ =>
        dsimp only; split
        · exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
                 fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩
        · exact ⟨hLen, hPend⟩
  | deviceCompleteSuspend succeeded =>
    unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hC := hDc ({ st with
            status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none })
        exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
               fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
      · simp only [↓reduceIte]; exact ⟨hLen, hPend⟩
    · exact ⟨hLen, hPend⟩
  | deviceCompleteResume succeeded =>
    unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hC := hDc ({ st with
            status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none })
        exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
               fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
      · simp only [↓reduceIte]
        have hFlushed : minLen ≤ (st.pendingConfigSpace.getD st.configSpace).bytes.length := by
          cases hP0 : st.pendingConfigSpace with
          | none => exact hLen
          | some p0 => exact hPend p0 hP0
        split
        · have hC := hDc ({ st with
              status := STATUS_INIT_DRIVER_OK
              suspendTransition := .none
              deferredConfigChange := false
              configSpace := st.pendingConfigSpace.getD st.configSpace
              pendingConfigSpace := none })
          exact ⟨by simpa [PciStepOutcome.state, hC.1] using hFlushed,
                 fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
        · exact ⟨hFlushed, fun pcs hp => by cases hp⟩
    · exact ⟨hLen, hPend⟩
  | writeCommon offset width val =>
    have hWAddr : ∀ f,
        minLen ≤ (writePciQueueAddrHalf pciCfg st f).state.configSpace.bytes.length ∧
        (∀ pcs, (writePciQueueAddrHalf pciCfg st f).state.pendingConfigSpace = some pcs →
          minLen ≤ pcs.bytes.length) := by
      intro f; unfold writePciQueueAddrHalf
      repeat (first | exact ⟨hLen, hPend⟩ | split |
        exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
          fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    unfold stepPci stepPciWriteCommon; dsimp only
    split
    all_goals try exact ⟨hLen, hPend⟩
    all_goals try (split <;> exact ⟨hLen, hPend⟩)
    all_goals try exact hWAddr _
    · cases validateStatusWrite st.status val _ _ with
      | reset =>
        exact ⟨hLen, fun pcs hp => by simp [PciStepOutcome.state, resetPciState, initPciState] at hp⟩
      | failedLatched _ =>
        exact ⟨hLen, fun pcs hp => by cases hp⟩
      | advanced _ | suspendRequested _ | resumeRequested _ | featuresOkRejected _ | rejected _ =>
        exact ⟨hLen, hPend⟩
    · cases lookupPciQueue? pciCfg st st.queueSelect with
      | none => exact ⟨hLen, hPend⟩
      | some _ =>
        dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split |
          exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
            fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    · split
      · exact ⟨hLen, hPend⟩
      · cases lookupPciQueue? pciCfg st st.queueSelect with
        | none => exact ⟨hLen, hPend⟩
        | some _ =>
          dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split |
            exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
              fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    · repeat (first | exact ⟨hLen, hPend⟩ | split |
        exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
          fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    · repeat (first | exact ⟨hLen, hPend⟩ | split |
        exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
          fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)

private theorem stepMmio_preserves_cfgLen_and_pending
    (mmioCfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction) (minLen : Nat)
    (hLen : minLen ≤ st.configSpace.bytes.length)
    (hPend : ∀ pcs, st.pendingConfigSpace = some pcs → minLen ≤ pcs.bytes.length) :
    minLen ≤ (stepMmio mmioCfg st act).state.configSpace.bytes.length ∧
    (∀ pcs, (stepMmio mmioCfg st act).state.pendingConfigSpace = some pcs →
      minLen ≤ pcs.bytes.length) := by
  cases act with
  | readReg offset width =>
    unfold stepMmio stepMmioRead; dsimp only
    repeat (first | exact ⟨hLen, hPend⟩ | split |
      (cases st.configSpace.readLE? (offset - MMIO_REG_CONFIG_BASE) width <;> exact ⟨hLen, hPend⟩) |
      (cases st.queues[st.queueSelect]? <;> exact ⟨hLen, hPend⟩) |
      (cases st.shmRegions[st.shmSel]? <;> exact ⟨hLen, hPend⟩))
  | deviceSignalUsed qIdx =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases st.queues[qIdx]? with
      | none => exact ⟨hLen, hPend⟩
      | some _ => dsimp only; split <;> exact ⟨hLen, hPend⟩
  | deviceUpdateConfig offset newBytes =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · split
      · cases hU : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
        | none => exact ⟨hLen, hPend⟩
        | some cs' =>
          refine ⟨hLen, ?_⟩
          intro pcs hEq; cases hEq
          rw [configSpace_deviceUpdate?_length hU]
          cases hP0 : st.pendingConfigSpace with
          | none => exact hLen
          | some p0 => exact hPend p0 hP0
      · cases hU : st.configSpace.deviceUpdate? offset newBytes with
        | none => dsimp only; exact ⟨hLen, hPend⟩
        | some cs' =>
          have hCsLen : minLen ≤ cs'.bytes.length := by
            rw [configSpace_deviceUpdate?_length hU]; exact hLen
          dsimp only; split <;> exact ⟨hCsLen, hPend⟩
  | deviceSignalNeedsReset =>
    exact ⟨hLen, fun pcs hp => by cases hp⟩
  | completeQueueReset qIdx =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases st.queues[qIdx]? with
      | none => exact ⟨hLen, hPend⟩
      | some _ => dsimp only; split <;> exact ⟨hLen, hPend⟩
  | deviceCompleteSuspend succeeded =>
    unfold stepMmio; dsimp only; split
    · cases succeeded
      · exact ⟨hLen, fun pcs hp => by cases hp⟩
      · exact ⟨hLen, hPend⟩
    · exact ⟨hLen, hPend⟩
  | deviceCompleteResume succeeded =>
    unfold stepMmio; dsimp only; split
    · cases succeeded
      · exact ⟨hLen, fun pcs hp => by cases hp⟩
      · have hFlushed : minLen ≤ (st.pendingConfigSpace.getD st.configSpace).bytes.length := by
          cases hP0 : st.pendingConfigSpace with
          | none => exact hLen
          | some p0 => exact hPend p0 hP0
        exact ⟨hFlushed, fun pcs hp => by cases hp⟩
    · exact ⟨hLen, hPend⟩
  | writeReg offset width val =>
    unfold stepMmio stepMmioWrite; dsimp only
    by_cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp only [hPh, ite_true]; exact ⟨hLen, hPend⟩
    · simp only [hPh, Bool.false_eq_true, ite_false]
      by_cases hCfg : offset ≥ MMIO_REG_CONFIG_BASE
      · simp only [hCfg, ite_true]
        by_cases hRO : (!canWriteConfigSpace st.status) = true
        · simp only [hRO, ite_true]; exact ⟨hLen, hPend⟩
        · simp only [hRO, Bool.false_eq_true, ite_false]
          cases hW : st.configSpace.writeLE? (offset - MMIO_REG_CONFIG_BASE) width val with
          | none => dsimp only; exact ⟨hLen, hPend⟩
          | some cs' =>
            dsimp only [MmioStepOutcome.state]
            exact ⟨by rw [configSpace_writeLE?_length hW]; exact hLen, hPend⟩
      · simp only [hCfg, ite_false]
        by_cases hWA : (width != 4 || offset % 4 != 0) = true
        · simp only [hWA, ite_true]; exact ⟨hLen, hPend⟩
        · simp only [hWA, Bool.false_eq_true, ite_false]
          by_cases hSt : offset = MMIO_REG_STATUS
          · subst hSt
            simp only [MMIO_REG_STATUS]
            cases validateStatusWrite st.status (val % U32_MOD) _ _ with
            | reset =>
              exact ⟨hLen, fun pcs hp => by simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hp⟩
            | failedLatched _ => exact ⟨hLen, fun pcs hp => by cases hp⟩
            | advanced _ | suspendRequested _ | resumeRequested _ | featuresOkRejected _ | rejected _ =>
              exact ⟨hLen, hPend⟩
          · split
            all_goals try exact absurd rfl hSt
            all_goals try exact ⟨hLen, hPend⟩
            all_goals try (unfold writeMmioQueueAddrHalf; repeat (first | exact ⟨hLen, hPend⟩ | split))
            all_goals try (repeat (first | exact ⟨hLen, hPend⟩ | split))

private theorem stepPci_preserves_zero_cfg
    (pciCfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (hZero : st.configSpace = { bytes := [], generation := 0 })
    (hNoPend : st.pendingConfigSpace = none)
    (hNotUpd : ∀ off bs, act ≠ .deviceUpdateConfig off bs) :
    (stepPci pciCfg st act).state.configSpace = { bytes := [], generation := 0 } ∧
    (stepPci pciCfg st act).state.pendingConfigSpace = none := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).configSpace = s.configSpace ∧
      (deliverPciQueueIrq pciCfg s q).pendingConfigSpace = s.pendingConfigSpace := by
    intro s q; unfold deliverPciQueueIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hUpd : ∀ (s : PciState) (q : Nat) (f : QueueSlotConfig → QueueSlotConfig),
      (updatePciQueue pciCfg s q f).configSpace = s.configSpace ∧
      (updatePciQueue pciCfg s q f).pendingConfigSpace = s.pendingConfigSpace := by
    intro s q f; unfold updatePciQueue; split <;> (try split) <;> exact ⟨rfl, rfl⟩
  cases act with
  | deviceUpdateConfig off bs => exact False.elim (hNotUpd off bs rfl)
  | readCommon offset width =>
    unfold stepPci stepPciReadCommon; dsimp only; repeat (first | exact ⟨hZero, hNoPend⟩ | split)
  | readIsr => exact ⟨hZero, hNoPend⟩
  | notifyQueue _ _ =>
    unfold stepPci; dsimp only; repeat (first | exact ⟨hZero, hNoPend⟩ | split)
  | readDeviceConfig offset width =>
    unfold stepPci; dsimp only; split
    · exact ⟨hZero, hNoPend⟩
    · cases st.configSpace.readLE? offset width <;> exact ⟨hZero, hNoPend⟩
  | writeDeviceConfig offset width val =>
    have hW : st.configSpace.writeLE? offset width val = none := by
      rw [hZero]; exact configSpace_writeLE?_empty 0 offset width val
    unfold stepPci; dsimp only; split
    · exact ⟨hZero, hNoPend⟩
    · rw [hW]; exact ⟨hZero, hNoPend⟩
  | deviceSignalUsed qIdx =>
    unfold stepPci; dsimp only; split
    · exact ⟨hZero, hNoPend⟩
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => exact ⟨hZero, hNoPend⟩
      | some _ =>
        dsimp only; split
        · exact ⟨(hDq st qIdx).1.trans hZero, (hDq st qIdx).2.trans hNoPend⟩
        · exact ⟨hZero, hNoPend⟩
  | deviceSignalNeedsReset =>
    unfold stepPci; dsimp only; split
    · exact ⟨(hDc _).1.trans hZero, (hDc _).2⟩
    · exact ⟨hZero, rfl⟩
  | completeQueueReset qIdx =>
    unfold stepPci; dsimp only; split
    · exact ⟨hZero, hNoPend⟩
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => exact ⟨hZero, hNoPend⟩
      | some _ =>
        dsimp only; split
        · exact ⟨(hUpd st qIdx _).1.trans hZero, (hUpd st qIdx _).2.trans hNoPend⟩
        · exact ⟨hZero, hNoPend⟩
  | deviceCompleteSuspend succeeded =>
    unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨(hDc _).1.trans hZero, (hDc _).2⟩
      · simp only [↓reduceIte]; exact ⟨hZero, hNoPend⟩
    · exact ⟨hZero, hNoPend⟩
  | deviceCompleteResume succeeded =>
    unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨(hDc _).1.trans hZero, (hDc _).2⟩
      · simp only [↓reduceIte, hNoPend, Option.getD_none]
        split
        · exact ⟨(hDc _).1.trans hZero, (hDc _).2⟩
        · exact ⟨hZero, rfl⟩
    · exact ⟨hZero, hNoPend⟩
  | writeCommon offset width val =>
    have hWAddr : ∀ f,
        (writePciQueueAddrHalf pciCfg st f).state.configSpace = { bytes := [], generation := 0 } ∧
        (writePciQueueAddrHalf pciCfg st f).state.pendingConfigSpace = none := by
      intro f; unfold writePciQueueAddrHalf
      repeat (first | exact ⟨hZero, hNoPend⟩ | split |
        exact ⟨(hUpd st st.queueSelect _).1.trans hZero, (hUpd st st.queueSelect _).2.trans hNoPend⟩)
    unfold stepPci stepPciWriteCommon; dsimp only
    split
    all_goals try exact ⟨hZero, hNoPend⟩
    all_goals try (split <;> exact ⟨hZero, hNoPend⟩)
    all_goals try exact hWAddr _
    · cases validateStatusWrite st.status val _ _ with
      | reset =>
        exact ⟨hZero, by simp [PciStepOutcome.state, resetPciState, initPciState]⟩
      | failedLatched _ => exact ⟨hZero, rfl⟩
      | advanced _ | suspendRequested _ | resumeRequested _ | featuresOkRejected _ | rejected _ =>
        exact ⟨hZero, hNoPend⟩
    · cases lookupPciQueue? pciCfg st st.queueSelect with
      | none => exact ⟨hZero, hNoPend⟩
      | some _ =>
        dsimp only; repeat (first | exact ⟨hZero, hNoPend⟩ | split |
          exact ⟨(hUpd st st.queueSelect _).1.trans hZero, (hUpd st st.queueSelect _).2.trans hNoPend⟩)
    · split
      · exact ⟨hZero, hNoPend⟩
      · cases lookupPciQueue? pciCfg st st.queueSelect with
        | none => exact ⟨hZero, hNoPend⟩
        | some _ =>
          dsimp only; repeat (first | exact ⟨hZero, hNoPend⟩ | split |
            exact ⟨(hUpd st st.queueSelect _).1.trans hZero, (hUpd st st.queueSelect _).2.trans hNoPend⟩)
    · repeat (first | exact ⟨hZero, hNoPend⟩ | split |
        exact ⟨(hUpd st st.queueSelect _).1.trans hZero, (hUpd st st.queueSelect _).2.trans hNoPend⟩)
    · repeat (first | exact ⟨hZero, hNoPend⟩ | split |
        exact ⟨(hUpd st st.queueSelect _).1.trans hZero, (hUpd st st.queueSelect _).2.trans hNoPend⟩)

private theorem stepMmio_preserves_zero_cfg
    (mmioCfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hZero : st.configSpace = { bytes := [], generation := 0 })
    (hNoPend : st.pendingConfigSpace = none)
    (hNotUpd : ∀ off bs, act ≠ .deviceUpdateConfig off bs) :
    (stepMmio mmioCfg st act).state.configSpace = { bytes := [], generation := 0 } ∧
    (stepMmio mmioCfg st act).state.pendingConfigSpace = none := by
  cases act with
  | deviceUpdateConfig off bs => exact False.elim (hNotUpd off bs rfl)
  | readReg offset width =>
    unfold stepMmio stepMmioRead; dsimp only
    repeat (first | exact ⟨hZero, hNoPend⟩ | split |
      (cases st.configSpace.readLE? (offset - MMIO_REG_CONFIG_BASE) width <;> exact ⟨hZero, hNoPend⟩) |
      (cases st.queues[st.queueSelect]? <;> exact ⟨hZero, hNoPend⟩) |
      (cases st.shmRegions[st.shmSel]? <;> exact ⟨hZero, hNoPend⟩))
  | deviceSignalUsed qIdx =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hZero, hNoPend⟩
    · cases st.queues[qIdx]? with
      | none => exact ⟨hZero, hNoPend⟩
      | some _ => dsimp only; split <;> exact ⟨hZero, hNoPend⟩
  | deviceSignalNeedsReset =>
    exact ⟨hZero, rfl⟩
  | completeQueueReset qIdx =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hZero, hNoPend⟩
    · cases st.queues[qIdx]? with
      | none => exact ⟨hZero, hNoPend⟩
      | some _ => dsimp only; split <;> exact ⟨hZero, hNoPend⟩
  | deviceCompleteSuspend succeeded =>
    unfold stepMmio; dsimp only; split
    · cases succeeded
      · exact ⟨hZero, rfl⟩
      · exact ⟨hZero, hNoPend⟩
    · exact ⟨hZero, hNoPend⟩
  | deviceCompleteResume succeeded =>
    unfold stepMmio; dsimp only; split
    · cases succeeded
      · exact ⟨hZero, rfl⟩
      · simp only [MmioStepOutcome.state, hNoPend, Option.getD_none]; exact ⟨hZero, rfl⟩
    · exact ⟨hZero, hNoPend⟩
  | writeReg offset width val =>
    unfold stepMmio stepMmioWrite; dsimp only
    by_cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp only [hPh, ite_true]; exact ⟨hZero, hNoPend⟩
    · simp only [hPh, Bool.false_eq_true, ite_false]
      by_cases hCfg : offset ≥ MMIO_REG_CONFIG_BASE
      · simp only [hCfg, ite_true]
        by_cases hRO : (!canWriteConfigSpace st.status) = true
        · simp only [hRO, ite_true]; exact ⟨hZero, hNoPend⟩
        · simp only [hRO, Bool.false_eq_true, ite_false]
          have hW : st.configSpace.writeLE? (offset - MMIO_REG_CONFIG_BASE) width val = none := by
            rw [hZero]; exact configSpace_writeLE?_empty 0 (offset - MMIO_REG_CONFIG_BASE) width val
          rw [hW]; exact ⟨hZero, hNoPend⟩
      · simp only [hCfg, ite_false]
        by_cases hWA : (width != 4 || offset % 4 != 0) = true
        · simp only [hWA, ite_true]; exact ⟨hZero, hNoPend⟩
        · simp only [hWA, Bool.false_eq_true, ite_false]
          by_cases hSt : offset = MMIO_REG_STATUS
          · subst hSt
            simp only [MMIO_REG_STATUS]
            cases validateStatusWrite st.status (val % U32_MOD) _ _ with
            | reset =>
              exact ⟨hZero, by simp [MmioStepOutcome.state, resetMmioState, initMmioState]⟩
            | failedLatched _ => exact ⟨hZero, rfl⟩
            | advanced _ | suspendRequested _ | resumeRequested _ | featuresOkRejected _ | rejected _ =>
              exact ⟨hZero, hNoPend⟩
          · split
            all_goals try exact absurd rfl hSt
            all_goals try exact ⟨hZero, hNoPend⟩
            all_goals try (unfold writeMmioQueueAddrHalf; repeat (first | exact ⟨hZero, hNoPend⟩ | split))
            all_goals try (repeat (first | exact ⟨hZero, hNoPend⟩ | split))

private theorem stepPciBridgedQueueOp_preserves_cfg_props
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepPciBridgedQueueOp pciCfg pol bs qIdx op).1.transport.configSpace = bs.transport.configSpace ∧
    ((stepPciBridgedQueueOp pciCfg pol bs qIdx op).1.transport.pendingConfigSpace = bs.transport.pendingConfigSpace ∨
     (stepPciBridgedQueueOp pciCfg pol bs qIdx op).1.transport.pendingConfigSpace = none) := by
  have hDq : ∀ s : PciState, (deliverPciQueueIrq pciCfg s qIdx).configSpace = s.configSpace ∧
      (deliverPciQueueIrq pciCfg s qIdx).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciQueueIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hNr : ∀ s : PciState,
      (stepPci pciCfg s .deviceSignalNeedsReset).state.configSpace = s.configSpace ∧
      (stepPci pciCfg s .deviceSignalNeedsReset).state.pendingConfigSpace = none := by
    intro s; unfold stepPci; dsimp only; split
    · exact ⟨(hDc _).1, (hDc _).2⟩
    · exact ⟨rfl, rfl⟩
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? pciCfg bs.transport qIdx with
  | none => dsimp only; repeat (first | exact ⟨rfl, Or.inl rfl⟩ | split)
  | some q =>
    dsimp only; split
    · repeat (first | exact ⟨rfl, Or.inl rfl⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨rfl, Or.inl rfl⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨rfl, Or.inl rfl⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol pciCfg.ram st act).2 with
            | notified b =>
              cases b
              · dsimp only; split
                · exact ⟨(hNr _).1, Or.inr (hNr _).2⟩
                · exact ⟨rfl, Or.inl rfl⟩
              · dsimp only; split
                · exact ⟨(hNr _).1.trans (hDq _).1, Or.inr (hNr _).2⟩
                · exact ⟨(hDq _).1, Or.inl (hDq _).2⟩
            | _ =>
              dsimp only; split
              · exact ⟨(hNr _).1, Or.inr (hNr _).2⟩
              · exact ⟨rfl, Or.inl rfl⟩
        | packed st =>
          cases op with
          | split _ => exact ⟨rfl, Or.inl rfl⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol pciCfg.ram st act).2 with
            | notified b =>
              cases b
              · dsimp only; split
                · exact ⟨(hNr _).1, Or.inr (hNr _).2⟩
                · exact ⟨rfl, Or.inl rfl⟩
              · dsimp only; split
                · exact ⟨(hNr _).1.trans (hDq _).1, Or.inr (hNr _).2⟩
                · exact ⟨(hDq _).1, Or.inl (hDq _).2⟩
            | _ =>
              dsimp only; split
              · exact ⟨(hNr _).1, Or.inr (hNr _).2⟩
              · exact ⟨rfl, Or.inl rfl⟩

private theorem stepMmioBridgedQueueOp_preserves_cfg_props
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepMmioBridgedQueueOp mmioCfg pol bs qIdx op).1.transport.configSpace = bs.transport.configSpace ∧
    ((stepMmioBridgedQueueOp mmioCfg pol bs qIdx op).1.transport.pendingConfigSpace = bs.transport.pendingConfigSpace ∨
     (stepMmioBridgedQueueOp mmioCfg pol bs qIdx op).1.transport.pendingConfigSpace = none) := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
  | none => dsimp only; repeat (first | exact ⟨rfl, Or.inl rfl⟩ | split)
  | some q =>
    dsimp only; split
    · repeat (first | exact ⟨rfl, Or.inl rfl⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨rfl, Or.inl rfl⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨rfl, Or.inl rfl⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol mmioCfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> first
                | exact ⟨rfl, Or.inl rfl⟩
                | exact ⟨rfl, Or.inr rfl⟩)
            | _ =>
              dsimp only; split
              · exact ⟨rfl, Or.inr rfl⟩
              · exact ⟨rfl, Or.inl rfl⟩
        | packed st =>
          cases op with
          | split _ => exact ⟨rfl, Or.inl rfl⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol mmioCfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> first
                | exact ⟨rfl, Or.inl rfl⟩
                | exact ⟨rfl, Or.inr rfl⟩)
            | _ =>
              dsimp only; split
              · exact ⟨rfl, Or.inr rfl⟩
              · exact ⟨rfl, Or.inl rfl⟩

private theorem latchPciDeviceFault_preserves_cfg_props
    (pciCfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) :
    (latchPciDeviceFault pciCfg bs qIdx).1.transport.configSpace = bs.transport.configSpace ∧
    ((latchPciDeviceFault pciCfg bs qIdx).1.transport.pendingConfigSpace = bs.transport.pendingConfigSpace ∨
     (latchPciDeviceFault pciCfg bs qIdx).1.transport.pendingConfigSpace = none) := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  unfold latchPciDeviceFault; dsimp only; split
  · unfold stepPci; dsimp only; split
    · exact ⟨(hDc _).1, Or.inr (hDc _).2⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · exact ⟨rfl, Or.inl rfl⟩

private theorem latchMmioDeviceFault_preserves_cfg_props
    (mmioCfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) :
    (latchMmioDeviceFault mmioCfg bs qIdx).1.transport.configSpace = bs.transport.configSpace ∧
    ((latchMmioDeviceFault mmioCfg bs qIdx).1.transport.pendingConfigSpace = bs.transport.pendingConfigSpace ∨
     (latchMmioDeviceFault mmioCfg bs qIdx).1.transport.pendingConfigSpace = none) := by
  unfold latchMmioDeviceFault; dsimp only; split
  · exact ⟨rfl, Or.inr rfl⟩
  · exact ⟨rfl, Or.inl rfl⟩

private theorem stepPci_locked_preserves_driverFeatures
    (pciCfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (hLocked : st.featuresLocked = true) :
    (stepPci pciCfg st act).state.featuresLocked = true →
    (stepPci pciCfg st act).state.driverFeatures = st.driverFeatures := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).driverFeatures = s.driverFeatures := by
    intro s; unfold deliverPciConfigIrq; repeat (first | rfl | split)
  have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).driverFeatures = s.driverFeatures := by
    intro s q; unfold deliverPciQueueIrq; repeat (first | rfl | split)
  cases act with
  | readCommon offset width =>
    intro _; unfold stepPci stepPciReadCommon; dsimp only; repeat (first | rfl | split)
  | readIsr => intro _; rfl
  | notifyQueue _ _ => intro _; unfold stepPci; dsimp only; repeat (first | rfl | split)
  | readDeviceConfig offset width =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases st.configSpace.readLE? offset width <;> rfl
  | writeDeviceConfig offset width val =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases st.configSpace.writeLE? offset width val <;> rfl
  | deviceUpdateConfig offset newBytes =>
    intro _; unfold stepPci; dsimp only; split
    · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes <;> rfl
    · cases st.configSpace.deviceUpdate? offset newBytes with
      | none => rfl
      | some cs' => dsimp only; split <;> first | exact hDc _ | rfl
  | deviceSignalUsed qIdx =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => rfl
      | some _ => dsimp only; split <;> first | exact hDq _ _ | rfl
  | deviceSignalNeedsReset =>
    intro _; unfold stepPci; dsimp only; split <;> first | exact hDc _ | rfl
  | completeQueueReset qIdx =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => rfl
      | some _ => dsimp only; split <;> first | exact updatePciQueue_driverFeatures _ _ _ _ | rfl
  | deviceCompleteSuspend succeeded =>
    intro _; unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hDc _
      · rfl
    · rfl
  | deviceCompleteResume succeeded =>
    intro _; unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hDc _
      · simp only [↓reduceIte]; split
        · exact hDc _
        · rfl
    · rfl
  | writeCommon offset width val =>
    have hWAddr : ∀ f, (writePciQueueAddrHalf pciCfg st f).state.driverFeatures = st.driverFeatures := by
      intro f; unfold writePciQueueAddrHalf
      repeat (first | rfl | exact updatePciQueue_driverFeatures _ _ _ _ | split)
    unfold stepPci stepPciWriteCommon; dsimp only
    split
    all_goals try (intro _; rfl)
    all_goals try (intro _; split <;> rfl)
    all_goals try (intro _; exact hWAddr _)
    · intro _; simp [hLocked, PciStepOutcome.state]
    · cases validateStatusWrite st.status val _ _ with
      | reset => intro hL'; simp [PciStepOutcome.state, resetPciState, initPciState] at hL'
      | advanced _ | suspendRequested _ | resumeRequested _ | failedLatched _
      | featuresOkRejected _ | rejected _ => intro _; rfl
    · intro _; cases lookupPciQueue? pciCfg st st.queueSelect with
      | none => rfl
      | some _ => dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures _ _ _ _ | split)
    · intro _; split
      · rfl
      · cases lookupPciQueue? pciCfg st st.queueSelect with
        | none => rfl
        | some _ => dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures _ _ _ _ | split)
    · intro _; repeat (first | rfl | exact updatePciQueue_driverFeatures _ _ _ _ | split)
    · intro _; repeat (first | rfl | exact updatePciQueue_driverFeatures _ _ _ _ | split)

private theorem stepMmio_locked_preserves_driverFeatures
    (mmioCfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hLocked : st.featuresLocked = true) :
    (stepMmio mmioCfg st act).state.featuresLocked = true →
    (stepMmio mmioCfg st act).state.driverFeatures = st.driverFeatures := by
  cases act with
  | readReg offset width =>
    intro _; unfold stepMmio stepMmioRead; dsimp only
    repeat (first | rfl | split |
      (cases st.configSpace.readLE? (offset - MMIO_REG_CONFIG_BASE) width <;> rfl) |
      (cases st.queues[st.queueSelect]? <;> rfl) |
      (cases st.shmRegions[st.shmSel]? <;> rfl))
  | deviceSignalUsed qIdx =>
    intro _; unfold stepMmio; dsimp only; split
    · rfl
    · cases st.queues[qIdx]? with
      | none => rfl
      | some _ => dsimp only; split <;> rfl
  | deviceUpdateConfig offset newBytes =>
    intro _; unfold stepMmio; dsimp only; split
    · rfl
    · split
      · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes <;> rfl
      · cases st.configSpace.deviceUpdate? offset newBytes with
        | none => rfl
        | some _ => dsimp only; split <;> rfl
  | deviceSignalNeedsReset => intro _; rfl
  | completeQueueReset qIdx =>
    intro _; unfold stepMmio; dsimp only; split
    · rfl
    · cases st.queues[qIdx]? with
      | none => rfl
      | some _ => dsimp only; split <;> rfl
  | deviceCompleteSuspend succeeded =>
    intro _; unfold stepMmio; dsimp only; split
    · cases succeeded <;> rfl
    · rfl
  | deviceCompleteResume succeeded =>
    intro _; unfold stepMmio; dsimp only; split
    · cases succeeded <;> rfl
    · rfl
  | writeReg offset width val =>
    unfold stepMmio stepMmioWrite; dsimp only
    by_cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · intro _; simp [hPh, MmioStepOutcome.state]
    · simp only [hPh, Bool.false_eq_true, ite_false]
      by_cases hCfg : offset ≥ MMIO_REG_CONFIG_BASE
      · intro _; simp only [hCfg, ite_true]; split
        · rfl
        · cases st.configSpace.writeLE? (offset - MMIO_REG_CONFIG_BASE) width val <;> rfl
      · simp only [hCfg, ite_false]
        by_cases hWA : (width != 4 || offset % 4 != 0) = true
        · intro _; simp [hWA, MmioStepOutcome.state]
        · simp only [hWA, Bool.false_eq_true, ite_false]
          by_cases hSt : offset = MMIO_REG_STATUS
          · subst hSt; simp only [MMIO_REG_STATUS]
            cases validateStatusWrite st.status (val % U32_MOD) _ _ with
            | reset => intro hL'; simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hL'
            | advanced _ | suspendRequested _ | resumeRequested _ | failedLatched _
            | featuresOkRejected _ | rejected _ => intro _; rfl
          · split
            all_goals try exact absurd rfl hSt
            all_goals try (intro _; rfl)
            all_goals try (intro _; simp [hLocked, MmioStepOutcome.state]; done)
            all_goals try (intro _; unfold writeMmioQueueAddrHalf; repeat (first | rfl | split))
            all_goals try (intro _; repeat (first | rfl | split))

private theorem pciWriteCommon_featuresLocked_transition_is_status
    (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat)
    (hWas : st.featuresLocked = false)
    (hNow : (stepPci cfg st (.writeCommon offset width val)).state.featuresLocked = true) :
    offset = PCI_COMMON_STATUS ∧ width = 1 ∧ val ≠ 0 := by
  by_cases hSW : offset = PCI_COMMON_STATUS ∧ width = 1
  · rcases hSW with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    intro hv0; subst hv0
    have hR0 := (T_pci_reset_complete cfg st).1
    rw [hR0] at hNow
    simp [PciStepOutcome.state, resetPciState, initPciState] at hNow
  · exfalso
    unfold stepPci stepPciWriteCommon at hNow
    dsimp only at hNow
    unfold writePciQueueAddrHalf at hNow
    split at hNow
    all_goals try exact hSW ⟨rfl, rfl⟩
    all_goals try (repeat (first
      | contradiction
      | (focus (simp [PciStepOutcome.state, updatePciQueue_featuresLocked, hWas] at hNow; done))
      | split at hNow))

private theorem mmioWrite_featuresLocked_transition_is_status
    (cfg : MmioDeviceConfig) (st : MmioState) (offset width val : Nat)
    (hWas : st.featuresLocked = false)
    (hNow : (stepMmio cfg st (.writeReg offset width val)).state.featuresLocked = true) :
    offset = MMIO_REG_STATUS ∧ width = 4 ∧ val % U32_MOD ≠ 0 := by
  by_cases hSW : offset = MMIO_REG_STATUS ∧ width = 4
  · rcases hSW with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    intro hv0
    unfold stepMmio stepMmioWrite at hNow
    dsimp only at hNow
    by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp [hPh, MmioStepOutcome.state, hWas] at hNow
    · simp only [hPh, MMIO_REG_STATUS, MMIO_REG_CONFIG_BASE] at hNow
      have hR0 := validateStatusWrite_zero_always_resets st.status
        (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
         driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
        (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND)
      rw [hv0, hR0] at hNow
      simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hNow
  · exfalso
    unfold stepMmio stepMmioWrite at hNow
    dsimp only at hNow
    by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp [hPh, MmioStepOutcome.state, hWas] at hNow
    · simp only [hPh, Bool.false_eq_true, ite_false] at hNow
      by_cases hCfg : offset ≥ MMIO_REG_CONFIG_BASE
      · simp only [hCfg, ite_true] at hNow
        repeat (first | contradiction | (focus (simp [MmioStepOutcome.state, hWas] at hNow; done)) | split at hNow)
      · simp only [hCfg, ite_false] at hNow
        by_cases hWA : (width != 4 || offset % 4 != 0) = true
        · simp [hWA, MmioStepOutcome.state, hWas] at hNow
        · simp only [hWA, Bool.false_eq_true, ite_false] at hNow
          have hW4 : width = 4 := by
            by_cases h : width = 4
            · exact h
            · exfalso; apply hWA; simp [h]
          split at hNow
          all_goals try exact hSW ⟨rfl, hW4⟩
          all_goals try ((try unfold writeMmioQueueAddrHalf at hNow); repeat (first
            | contradiction
            | (focus (simp [MmioStepOutcome.state, hWas] at hNow; done))
            | split at hNow))

private theorem validateStatusWrite_advanced_fok_cases
    (cur newVal : Nat) (acceptable suspNeg : Bool) (nextStatus : Nat)
    (hVal : validateStatusWrite cur newVal acceptable suspNeg = .advanced nextStatus)
    (hFok : statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK = true) :
    (cur = STATUS_INIT_DRIVER ∧ newVal = STATUS_INIT_FEATURES_OK) ∨
    cur = STATUS_INIT_FEATURES_OK := by
  cases (validateStatusWrite_iff_rel cur newVal acceptable suspNeg (.advanced nextStatus)).mp hVal with
  | advance_ack => exact absurd hFok (by decide)
  | advance_driver => exact absurd hFok (by decide)
  | advance_features_ok => exact Or.inl ⟨rfl, rfl⟩
  | advance_driver_ok => exact Or.inr rfl

private theorem pciDeviceInv_narrowQueues {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) {ds1 : PciDeviceState St}
    (hInv1 : PciDeviceInv (d.protocol cfg) pciCfg ds1)
    (hEmpty : ds1.bridged.activeQueues = []) :
    PciDeviceInv (d.protocol cfg) pciCfg
      { ds1 with bridged := { ds1.bridged with
          transport := { ds1.bridged.transport with
            queues := d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures
              ds1.bridged.transport.queues } } } := by
  rcases hInv1 with ⟨hCfg, ⟨hTInv, hSound, hComp⟩, hRam, hFeat⟩
  have hQSound := hLaw.onFeaturesLockedQueues_sound cfg ds1.bridged.transport.driverFeatures
    ds1.bridged.transport.queues
  have hAllDisabled : ∀ (i : Nat) (q : QueueSlotConfig),
      ds1.bridged.transport.queues[i]? = some q → q.enabled = false := by
    intro i q hqi
    cases hEn : q.enabled with
    | false => rfl
    | true =>
      have ⟨aq, hL, _, _⟩ := hComp i q (lookupPciQueue?_of_queues pciCfg ds1.bridged.transport hqi) hEn
      rw [hEmpty] at hL; cases hL
  have hDisNew : ∀ (i : Nat) (q' : QueueSlotConfig),
      (d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures ds1.bridged.transport.queues)[i]? = some q' →
      q'.enabled = false := by
    intro i q' hqi'
    rcases hQSound.2 i q' hqi' with ⟨q0, hq0, hEnEq⟩
    rw [hEnEq]; exact hAllDisabled i q0 hq0
  have hTInv' : PciInv pciCfg { ds1.bridged.transport with
      queues := d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures
        ds1.bridged.transport.queues } := by
    refine ⟨hQSound.1.trans hTInv.1, hTInv.2.1, hTInv.2.2.1, ?_, hTInv.2.2.2.2.1, hTInv.2.2.2.2.2⟩
    intro i q hqi hEn
    exact absurd hEn (by simp [hDisNew i q hqi])
  refine ⟨hCfg, ⟨hTInv', ?_, ?_⟩, hRam, hFeat⟩
  · intro p hp; rw [hEmpty] at hp; cases hp
  · intro i q hqi hEn
    unfold lookupPciQueue? at hqi
    cases hReg : (d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures ds1.bridged.transport.queues)[i]? with
    | some q0 =>
      rw [hReg] at hqi; cases hqi
      exact absurd hEn (by simp [hDisNew i q hReg])
    | none =>
      rw [hReg] at hqi; dsimp only at hqi
      have hOldNone : ds1.bridged.transport.queues[i]? = none := by
        cases hO : ds1.bridged.transport.queues[i]? with
        | none => rfl
        | some q0 =>
          have hLt : i < ds1.bridged.transport.queues.length := (List.getElem?_eq_some_iff.mp hO).1
          have hLt' : i < (d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures ds1.bridged.transport.queues).length := by
            rw [hQSound.1]; exact hLt
          rw [List.getElem?_eq_getElem hLt'] at hReg
          cases hReg
      have hLkpOld : lookupPciQueue? pciCfg ds1.bridged.transport i = some q := by
        unfold lookupPciQueue?
        simpa [hOldNone, pciAdminVqActive, hQSound.1] using hqi
      exact hComp i q hLkpOld hEn

private theorem mmioDeviceInv_narrowQueues {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) {ds1 : MmioDeviceState St}
    (hInv1 : MmioDeviceInv (d.protocol cfg) mmioCfg ds1)
    (hEmpty : ds1.bridged.activeQueues = []) :
    MmioDeviceInv (d.protocol cfg) mmioCfg
      { ds1 with bridged := { ds1.bridged with
          transport := { ds1.bridged.transport with
            queues := d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures
              ds1.bridged.transport.queues } } } := by
  rcases hInv1 with ⟨hCfg, ⟨hTInv, hSound, hComp⟩, hRam, hFeat⟩
  have hQSound := hLaw.onFeaturesLockedQueues_sound cfg ds1.bridged.transport.driverFeatures
    ds1.bridged.transport.queues
  have hAllDisabled : ∀ (i : Nat) (q : QueueSlotConfig),
      ds1.bridged.transport.queues[i]? = some q → q.enabled = false := by
    intro i q hqi
    cases hEn : q.enabled with
    | false => rfl
    | true =>
      have ⟨aq, hL, _, _⟩ := hComp i q hqi hEn
      rw [hEmpty] at hL; cases hL
  have hDisNew : ∀ (i : Nat) (q' : QueueSlotConfig),
      (d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures ds1.bridged.transport.queues)[i]? = some q' →
      q'.enabled = false := by
    intro i q' hqi'
    rcases hQSound.2 i q' hqi' with ⟨q0, hq0, hEnEq⟩
    rw [hEnEq]; exact hAllDisabled i q0 hq0
  have hTInv' : MmioInv mmioCfg { ds1.bridged.transport with
      queues := d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures
        ds1.bridged.transport.queues } := by
    refine ⟨hQSound.1.trans hTInv.1, hTInv.2.1, hTInv.2.2.1, ?_⟩
    intro i q hqi hEn
    exact absurd hEn (by simp [hDisNew i q hqi])
  refine ⟨hCfg, ⟨hTInv', ?_, ?_⟩, hRam, hFeat⟩
  · intro p hp; rw [hEmpty] at hp; cases hp
  · intro i q hqi hEn
    exact absurd hEn (by simp [hDisNew i q hqi])

private theorem ite_bool_imp_generic {α : Type} (b : Bool) (t e : α) (P Q : α → Prop)
    (h : P (if b = true then t else e))
    (ht : b = true → P t → Q t) (hf : b = false → P e → Q e) :
    Q (if b = true then t else e) := by
  cases hb : b
  · rw [hb] at h; exact hf hb h
  · rw [hb] at h; exact ht hb h

private theorem execDeviceProtocolChain_preserves_device_invs {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (st : St) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange)
    (hCfg : inv.ConfigValid cfg) (hSt : inv.StateInv cfg st) :
    match execDeviceProtocolChain (d.protocol cfg) st mem qIdx readable writable with
    | .completed st' _ _ =>
      inv.StateInv cfg st' ∧ (∀ df, inv.FeaturesLockedInv cfg df st → inv.FeaturesLockedInv cfg df st')
    | .faulted st' _ _ =>
      inv.StateInv cfg st' ∧ (∀ df, inv.FeaturesLockedInv cfg df st → inv.FeaturesLockedInv cfg df st') := by
  have hH := hLaw.handleChain_preserves_inv cfg st qIdx (readByteStream mem readable)
    (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) hCfg hSt
  unfold execDeviceProtocolChain; dsimp only
  cases hCall : (d.protocol cfg).handleChain st qIdx (readByteStream mem readable)
      (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) with
  | fault st' reason =>
    rw [hCall] at hH; exact hH
  | complete st' resp =>
    rw [hCall] at hH
    dsimp only
    by_cases h1 : resp.length > totalRangeBytes writable
    · simp only [h1, ↓reduceIte]; exact ⟨hSt, fun _ h => h⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : resp.length ≥ U32_MOD
      · simp only [h2, ↓reduceIte]; exact ⟨hSt, fun _ h => h⟩
      · simp only [h2, ↓reduceIte]; exact hH

private theorem stepPciDeviceQueue_preserves_virtioInv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (qAct : DeviceQueueAction) :
    VirtioPciInv d inv cfg pciCfg (stepPciDeviceQueue (d.protocol cfg) pciCfg pol ds qAct).1 := by
  have hQOpInv : ∀ (s : PciDeviceState St) (qIdx : Nat) (op : BridgedQueueOp),
      VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx op).1 } := by
    intro s qIdx op hS
    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx op
    have hC := stepPciBridgedQueueOp_preserves_cfg_props pciCfg pol s.bridged qIdx op
    refine ⟨hS.1, hS.2.1,
      ⟨hS.2.2.1.1, stepPciBridgedQueueOp_preserves_inv pciCfg pol hS.2.2.1.2.1 qIdx op,
       stepPciBridgedQueueOp_preserves_inFlight_ram pciCfg pol s.bridged qIdx op hS.2.2.1.2.2.1,
       by simpa [hF.1, hF.2] using hS.2.2.1.2.2.2⟩,
      hS.2.2.2.1,
      by rw [hC.1]; exact hS.2.2.2.2.1,
      (fun pcs hp => by
        rcases hC.2 with hEq | hNone
        · rw [hEq] at hp; exact hS.2.2.2.2.2.1 pcs hp
        · rw [hNone] at hp; cases hp),
      (fun hNoCfg => by
        have h0 := hS.2.2.2.2.2.2.1 hNoCfg
        refine ⟨hC.1.trans h0.1, ?_⟩
        rcases hC.2 with hEq | hNone
        · exact hEq.trans h0.2
        · exact hNone),
      fun hL => by simpa [hF.1, hF.2] using hS.2.2.2.2.2.2.2 (hF.1 ▸ hL)⟩
  have hPopS : ∀ s qIdx aIdx aHead dD iD, VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg (stepPciDevicePopSplit pciCfg pol s qIdx aIdx aHead dD iD).1 :=
    fun s qIdx aIdx aHead dD iD hS => hQOpInv s qIdx _ hS
  have hChkS : ∀ s qIdx aF uE, VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg (stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE).1 :=
    fun s qIdx aF uE hS => hQOpInv s qIdx _ hS
  have hPopP : ∀ s qIdx dD iD, VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg (stepPciDevicePopPacked pciCfg pol s qIdx dD iD).1 :=
    fun s qIdx dD iD hS => hQOpInv s qIdx _ hS
  have hChkP : ∀ s qIdx mode evOff, VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg (stepPciDeviceCheckPackedNotify pciCfg pol s qIdx mode evOff).1 :=
    fun s qIdx mode evOff hS => hQOpInv s qIdx _ hS
  have hCompS : ∀ s qIdx headIdx, VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg (stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol s qIdx headIdx).1 := by
    intro s qIdx headIdx hS
    have hD := stepPciDeviceCompleteSplit_preserves_inv (d.protocol cfg) pciCfg pol hS.2.2.1 qIdx headIdx
    unfold stepPciDeviceCompleteSplit at hD ⊢
    cases hq : s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS
    | some q =>
      dsimp only; split
      · split <;> exact hS
      · cases hLook : lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS
        | some aq =>
          cases aq with
          | packed _ => exact hS
          | split st =>
            dsimp only; split
            · exact hS
            · simp only [lookupSplitInFlight, hLook] at hD ⊢
              cases hFind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
              | none => dsimp only; split <;> exact hQOpInv s qIdx _ hS
              | some req =>
                dsimp only; split
                · split <;> exact hQOpInv s qIdx _ hS
                · have hExecInv := execDeviceProtocolChain_preserves_device_invs hLaw cfg s.devState s.mem qIdx
                    req.readable req.writable hS.1 hS.2.2.2.1
                  cases hEx : execDeviceProtocolChain (d.protocol cfg) s.devState s.mem qIdx req.readable req.writable with
                  | faulted dev' mem' reason =>
                    rw [hEx] at hExecInv
                    have hL := latchPciDeviceFault_preserves_inv pciCfg qIdx hS.2.2.1.2.1 hS.2.2.1.2.2.1
                    have hF := latchPciDeviceFault_features_unchanged pciCfg s.bridged qIdx
                    have hC := latchPciDeviceFault_preserves_cfg_props pciCfg s.bridged qIdx
                    refine ⟨hS.1, hS.2.1,
                      ⟨hS.2.2.1.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hS.2.2.1.2.2.2⟩,
                      hExecInv.1,
                      by rw [hC.1]; exact hS.2.2.2.2.1,
                      (fun pcs hp => by
                        rcases hC.2 with hEq | hNone
                        · rw [hEq] at hp; exact hS.2.2.2.2.2.1 pcs hp
                        · rw [hNone] at hp; cases hp),
                      (fun hNoCfg => by
                        have h0 := hS.2.2.2.2.2.2.1 hNoCfg
                        refine ⟨hC.1.trans h0.1, ?_⟩
                        rcases hC.2 with hEq | hNone
                        · exact hEq.trans h0.2
                        · exact hNone),
                      fun hLock => by
                        rw [hF.1] at hLock; rw [hF.2]
                        exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)⟩
                  | completed dev' mem' usedLen =>
                    rw [hEx] at hExecInv
                    dsimp only
                    split
                    · have hQ0 := hQOpInv s qIdx (.split (.completeUsed headIdx usedLen)) hS
                      have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.completeUsed headIdx usedLen))
                      refine ⟨hQ0.1, hQ0.2.1, hQ0.2.2.1, hExecInv.1, hQ0.2.2.2.2.1, hQ0.2.2.2.2.2.1, hQ0.2.2.2.2.2.2.1, ?_⟩
                      intro hLock
                      rw [hF.1] at hLock; rw [hF.2]
                      exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)
                    · exact hQOpInv s qIdx _ hS
                    · exact hQOpInv s qIdx _ hS
  have hCompP : ∀ s qIdx bufId, VirtioPciInv d inv cfg pciCfg s →
      VirtioPciInv d inv cfg pciCfg (stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol s qIdx bufId).1 := by
    intro s qIdx bufId hS
    unfold stepPciDeviceCompletePacked
    cases hq : s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS
    | some q =>
      dsimp only; split
      · split <;> exact hS
      · cases hLook : lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS
        | some aq =>
          cases aq with
          | split _ => exact hS
          | packed st =>
            dsimp only; split
            · exact hS
            · simp only [lookupPackedInFlight, hLook]
              cases hFind : st.inFlight.find? (fun r => r.bufferId == bufId) with
              | none => dsimp only; split <;> exact hQOpInv s qIdx _ hS
              | some req =>
                dsimp only; split
                · split <;> exact hQOpInv s qIdx _ hS
                · have hExecInv := execDeviceProtocolChain_preserves_device_invs hLaw cfg s.devState s.mem qIdx
                    req.readable req.writable hS.1 hS.2.2.2.1
                  cases hEx : execDeviceProtocolChain (d.protocol cfg) s.devState s.mem qIdx req.readable req.writable with
                  | faulted dev' mem' reason =>
                    rw [hEx] at hExecInv
                    have hL := latchPciDeviceFault_preserves_inv pciCfg qIdx hS.2.2.1.2.1 hS.2.2.1.2.2.1
                    have hF := latchPciDeviceFault_features_unchanged pciCfg s.bridged qIdx
                    have hC := latchPciDeviceFault_preserves_cfg_props pciCfg s.bridged qIdx
                    refine ⟨hS.1, hS.2.1,
                      ⟨hS.2.2.1.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hS.2.2.1.2.2.2⟩,
                      hExecInv.1,
                      by rw [hC.1]; exact hS.2.2.2.2.1,
                      (fun pcs hp => by
                        rcases hC.2 with hEq | hNone
                        · rw [hEq] at hp; exact hS.2.2.2.2.2.1 pcs hp
                        · rw [hNone] at hp; cases hp),
                      (fun hNoCfg => by
                        have h0 := hS.2.2.2.2.2.2.1 hNoCfg
                        refine ⟨hC.1.trans h0.1, ?_⟩
                        rcases hC.2 with hEq | hNone
                        · exact hEq.trans h0.2
                        · exact hNone),
                      fun hLock => by
                        rw [hF.1] at hLock; rw [hF.2]
                        exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)⟩
                  | completed dev' mem' usedLen =>
                    rw [hEx] at hExecInv
                    dsimp only
                    split
                    · have hQ0 := hQOpInv s qIdx (.packed (.completeUsed bufId usedLen)) hS
                      have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.completeUsed bufId usedLen))
                      refine ⟨hQ0.1, hQ0.2.1, hQ0.2.2.1, hExecInv.1, hQ0.2.2.2.2.1, hQ0.2.2.2.2.2.1, hQ0.2.2.2.2.2.2.1, ?_⟩
                      intro hLock
                      rw [hF.1] at hLock; rw [hF.2]
                      exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)
                    · exact hQOpInv s qIdx _ hS
                    · exact hQOpInv s qIdx _ hS
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD => exact hPopS ds qIdx aIdx aHead dD iD hInv
  | completeSplit qIdx headIdx => exact hCompS ds qIdx headIdx hInv
  | checkSplitNotify qIdx aF uE => exact hChkS ds qIdx aF uE hInv
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    have h1 := hPopS ds qIdx aIdx aHead dD iD hInv
    exact serveSplit_step_prop (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD)
      (fun req => stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol _ qIdx req.headIdx)
      (fun s => stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE)
      h1 (fun req _ => hCompS _ qIdx req.headIdx h1)
      (fun req _ _ _ _ => hChkS _ qIdx aF uE (hCompS _ qIdx req.headIdx h1))
  | popPacked qIdx dD iD => exact hPopP ds qIdx dD iD hInv
  | completePacked qIdx bid => exact hCompP ds qIdx bid hInv
  | checkPackedNotify qIdx mode evOff => exact hChkP ds qIdx mode evOff hInv
  | servePacked qIdx dD iD mode evOff =>
    have h1 := hPopP ds qIdx dD iD hInv
    exact servePacked_step_prop (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD)
      (fun req => stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol _ qIdx req.bufferId)
      (fun s => stepPciDeviceCheckPackedNotify pciCfg pol s qIdx mode evOff)
      h1 (fun req _ => hCompP _ qIdx req.bufferId h1)
      (fun req _ _ _ _ _ => hChkP _ qIdx mode evOff (hCompP _ qIdx req.bufferId h1))

private theorem stepMmioDeviceQueue_preserves_virtioInv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (qAct : DeviceQueueAction) :
    VirtioMmioInv d inv cfg mmioCfg (stepMmioDeviceQueue (d.protocol cfg) mmioCfg pol ds qAct).1 := by
  have hQOpInv : ∀ (s : MmioDeviceState St) (qIdx : Nat) (op : BridgedQueueOp),
      VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg { s with bridged := (stepMmioBridgedQueueOp mmioCfg pol s.bridged qIdx op).1 } := by
    intro s qIdx op hS
    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx op
    have hC := stepMmioBridgedQueueOp_preserves_cfg_props mmioCfg pol s.bridged qIdx op
    refine ⟨hS.1, hS.2.1,
      ⟨hS.2.2.1.1, stepMmioBridgedQueueOp_preserves_inv mmioCfg pol hS.2.2.1.2.1 qIdx op,
       stepMmioBridgedQueueOp_preserves_inFlight_ram mmioCfg pol s.bridged qIdx op hS.2.2.1.2.2.1,
       by simpa [hF.1, hF.2] using hS.2.2.1.2.2.2⟩,
      hS.2.2.2.1,
      by rw [hC.1]; exact hS.2.2.2.2.1,
      (fun pcs hp => by
        rcases hC.2 with hEq | hNone
        · rw [hEq] at hp; exact hS.2.2.2.2.2.1 pcs hp
        · rw [hNone] at hp; cases hp),
      (fun hNoCfg => by
        have h0 := hS.2.2.2.2.2.2.1 hNoCfg
        refine ⟨hC.1.trans h0.1, ?_⟩
        rcases hC.2 with hEq | hNone
        · exact hEq.trans h0.2
        · exact hNone),
      fun hL => by simpa [hF.1, hF.2] using hS.2.2.2.2.2.2.2 (hF.1 ▸ hL)⟩
  have hPopS : ∀ s qIdx aIdx aHead dD iD, VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg (stepMmioDevicePopSplit mmioCfg pol s qIdx aIdx aHead dD iD).1 :=
    fun s qIdx aIdx aHead dD iD hS => hQOpInv s qIdx _ hS
  have hChkS : ∀ s qIdx aF uE, VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg (stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE).1 :=
    fun s qIdx aF uE hS => hQOpInv s qIdx _ hS
  have hPopP : ∀ s qIdx dD iD, VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg (stepMmioDevicePopPacked mmioCfg pol s qIdx dD iD).1 :=
    fun s qIdx dD iD hS => hQOpInv s qIdx _ hS
  have hChkP : ∀ s qIdx mode evOff, VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg (stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx mode evOff).1 :=
    fun s qIdx mode evOff hS => hQOpInv s qIdx _ hS
  have hCompS : ∀ s qIdx headIdx, VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg (stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol s qIdx headIdx).1 := by
    intro s qIdx headIdx hS
    unfold stepMmioDeviceCompleteSplit
    cases hq : s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS
    | some q =>
      dsimp only; split
      · split <;> exact hS
      · cases hLook : lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS
        | some aq =>
          cases aq with
          | packed _ => exact hS
          | split st =>
            dsimp only; split
            · exact hS
            · simp only [lookupSplitInFlight, hLook]
              cases hFind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
              | none => dsimp only; split <;> exact hQOpInv s qIdx _ hS
              | some req =>
                dsimp only; split
                · split <;> exact hQOpInv s qIdx _ hS
                · have hExecInv := execDeviceProtocolChain_preserves_device_invs hLaw cfg s.devState s.mem qIdx
                    req.readable req.writable hS.1 hS.2.2.2.1
                  cases hEx : execDeviceProtocolChain (d.protocol cfg) s.devState s.mem qIdx req.readable req.writable with
                  | faulted dev' mem' reason =>
                    rw [hEx] at hExecInv
                    have hL := latchMmioDeviceFault_preserves_inv mmioCfg qIdx hS.2.2.1.2.1 hS.2.2.1.2.2.1
                    have hF := latchMmioDeviceFault_features_unchanged mmioCfg s.bridged qIdx
                    have hC := latchMmioDeviceFault_preserves_cfg_props mmioCfg s.bridged qIdx
                    refine ⟨hS.1, hS.2.1,
                      ⟨hS.2.2.1.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hS.2.2.1.2.2.2⟩,
                      hExecInv.1,
                      by rw [hC.1]; exact hS.2.2.2.2.1,
                      (fun pcs hp => by
                        rcases hC.2 with hEq | hNone
                        · rw [hEq] at hp; exact hS.2.2.2.2.2.1 pcs hp
                        · rw [hNone] at hp; cases hp),
                      (fun hNoCfg => by
                        have h0 := hS.2.2.2.2.2.2.1 hNoCfg
                        refine ⟨hC.1.trans h0.1, ?_⟩
                        rcases hC.2 with hEq | hNone
                        · exact hEq.trans h0.2
                        · exact hNone),
                      fun hLock => by
                        rw [hF.1] at hLock; rw [hF.2]
                        exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)⟩
                  | completed dev' mem' usedLen =>
                    rw [hEx] at hExecInv
                    dsimp only
                    split
                    · have hQ0 := hQOpInv s qIdx (.split (.completeUsed headIdx usedLen)) hS
                      have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.completeUsed headIdx usedLen))
                      refine ⟨hQ0.1, hQ0.2.1, hQ0.2.2.1, hExecInv.1, hQ0.2.2.2.2.1, hQ0.2.2.2.2.2.1, hQ0.2.2.2.2.2.2.1, ?_⟩
                      intro hLock
                      rw [hF.1] at hLock; rw [hF.2]
                      exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)
                    · exact hQOpInv s qIdx _ hS
                    · exact hQOpInv s qIdx _ hS
  have hCompP : ∀ s qIdx bufId, VirtioMmioInv d inv cfg mmioCfg s →
      VirtioMmioInv d inv cfg mmioCfg (stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol s qIdx bufId).1 := by
    intro s qIdx bufId hS
    unfold stepMmioDeviceCompletePacked
    cases hq : s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS
    | some q =>
      dsimp only; split
      · split <;> exact hS
      · cases hLook : lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS
        | some aq =>
          cases aq with
          | split _ => exact hS
          | packed st =>
            dsimp only; split
            · exact hS
            · simp only [lookupPackedInFlight, hLook]
              cases hFind : st.inFlight.find? (fun r => r.bufferId == bufId) with
              | none => dsimp only; split <;> exact hQOpInv s qIdx _ hS
              | some req =>
                dsimp only; split
                · split <;> exact hQOpInv s qIdx _ hS
                · have hExecInv := execDeviceProtocolChain_preserves_device_invs hLaw cfg s.devState s.mem qIdx
                    req.readable req.writable hS.1 hS.2.2.2.1
                  cases hEx : execDeviceProtocolChain (d.protocol cfg) s.devState s.mem qIdx req.readable req.writable with
                  | faulted dev' mem' reason =>
                    rw [hEx] at hExecInv
                    have hL := latchMmioDeviceFault_preserves_inv mmioCfg qIdx hS.2.2.1.2.1 hS.2.2.1.2.2.1
                    have hF := latchMmioDeviceFault_features_unchanged mmioCfg s.bridged qIdx
                    have hC := latchMmioDeviceFault_preserves_cfg_props mmioCfg s.bridged qIdx
                    refine ⟨hS.1, hS.2.1,
                      ⟨hS.2.2.1.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hS.2.2.1.2.2.2⟩,
                      hExecInv.1,
                      by rw [hC.1]; exact hS.2.2.2.2.1,
                      (fun pcs hp => by
                        rcases hC.2 with hEq | hNone
                        · rw [hEq] at hp; exact hS.2.2.2.2.2.1 pcs hp
                        · rw [hNone] at hp; cases hp),
                      (fun hNoCfg => by
                        have h0 := hS.2.2.2.2.2.2.1 hNoCfg
                        refine ⟨hC.1.trans h0.1, ?_⟩
                        rcases hC.2 with hEq | hNone
                        · exact hEq.trans h0.2
                        · exact hNone),
                      fun hLock => by
                        rw [hF.1] at hLock; rw [hF.2]
                        exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)⟩
                  | completed dev' mem' usedLen =>
                    rw [hEx] at hExecInv
                    dsimp only
                    split
                    · have hQ0 := hQOpInv s qIdx (.packed (.completeUsed bufId usedLen)) hS
                      have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.completeUsed bufId usedLen))
                      refine ⟨hQ0.1, hQ0.2.1, hQ0.2.2.1, hExecInv.1, hQ0.2.2.2.2.1, hQ0.2.2.2.2.2.1, hQ0.2.2.2.2.2.2.1, ?_⟩
                      intro hLock
                      rw [hF.1] at hLock; rw [hF.2]
                      exact hExecInv.2 _ (hS.2.2.2.2.2.2.2 hLock)
                    · exact hQOpInv s qIdx _ hS
                    · exact hQOpInv s qIdx _ hS
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD => exact hPopS ds qIdx aIdx aHead dD iD hInv
  | completeSplit qIdx headIdx => exact hCompS ds qIdx headIdx hInv
  | checkSplitNotify qIdx aF uE => exact hChkS ds qIdx aF uE hInv
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    have h1 := hPopS ds qIdx aIdx aHead dD iD hInv
    exact serveSplit_step_prop (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD)
      (fun req => stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol _ qIdx req.headIdx)
      (fun s => stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE)
      h1 (fun req _ => hCompS _ qIdx req.headIdx h1)
      (fun req _ _ _ _ => hChkS _ qIdx aF uE (hCompS _ qIdx req.headIdx h1))
  | popPacked qIdx dD iD => exact hPopP ds qIdx dD iD hInv
  | completePacked qIdx bid => exact hCompP ds qIdx bid hInv
  | checkPackedNotify qIdx mode evOff => exact hChkP ds qIdx mode evOff hInv
  | servePacked qIdx dD iD mode evOff =>
    have h1 := hPopP ds qIdx dD iD hInv
    exact servePacked_step_prop (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD)
      (fun req => stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol _ qIdx req.bufferId)
      (fun s => stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx mode evOff)
      h1 (fun req _ => hCompP _ qIdx req.bufferId h1)
      (fun req _ _ _ _ _ => hChkP _ qIdx mode evOff (hCompP _ qIdx req.bufferId h1))

private theorem stepPciBridged_preserves_cfg_and_feats
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (act : PciAction) (memAvailIdx : Option UInt16) (minLen : Nat)
    (hLen : minLen ≤ bs.transport.configSpace.bytes.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → minLen ≤ pcs.bytes.length) :
    let (b', _, _) := stepPciBridged pciCfg pol bs act memAvailIdx
    minLen ≤ b'.transport.configSpace.bytes.length ∧
    (∀ pcs, b'.transport.pendingConfigSpace = some pcs → minLen ≤ pcs.bytes.length) ∧
    b'.transport.featuresLocked = (stepPci pciCfg bs.transport act).state.featuresLocked ∧
    b'.transport.driverFeatures = (stepPci pciCfg bs.transport act).state.driverFeatures ∧
    (bs.transport.featuresLocked = true → b'.transport.featuresLocked = true →
      b'.transport.driverFeatures = bs.transport.driverFeatures) ∧
    (bs.transport.configSpace = { bytes := [], generation := 0 } →
      bs.transport.pendingConfigSpace = none →
      (∀ off bs0, act ≠ .deviceUpdateConfig off bs0) →
      b'.transport.configSpace = { bytes := [], generation := 0 } ∧
      b'.transport.pendingConfigSpace = none) := by
  have hCP0 := stepPci_preserves_cfgLen_and_pending pciCfg bs.transport act minLen hLen hPend
  have hDF0 := stepPci_locked_preserves_driverFeatures pciCfg bs.transport act
  have hZ0 := stepPci_preserves_zero_cfg pciCfg bs.transport act
  unfold stepPciBridged
  cases hOut : stepPci pciCfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hCP0 hDF0 hZ0; dsimp only [PciStepOutcome.state] at hCP0 hDF0 hZ0
    exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
  | ok t' =>
    rw [hOut] at hCP0 hDF0 hZ0; dsimp only [PciStepOutcome.state] at hCP0 hDF0 hZ0
    cases act with
    | writeCommon offset width val =>
      dsimp only; split
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
      · split
        · cases lookupPciQueue? pciCfg t' bs.transport.queueSelect <;>
            exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
        · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
    | notifyQueue _ rawVal =>
      dsimp only
      cases resolvePciNotifyQueueIdx pciCfg t' rawVal with
      | none => exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
      | some qIdx =>
        dsimp only
        cases lookupActiveQueue bs.activeQueues qIdx with
        | none => exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
        | some aq =>
          cases aq with
          | split st =>
            let op := BridgedQueueOp.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st memAvailIdx)
            have hC1 := stepPciBridgedQueueOp_preserves_cfg_props pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op
            have hF1 := stepPciBridgedQueueOp_features_unchanged pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op
            refine ⟨by rw [hC1.1]; exact hCP0.1,
              (fun pcs hp => by
                rcases hC1.2 with hEq | hNone
                · rw [hEq] at hp; exact hCP0.2 pcs hp
                · rw [hNone] at hp; cases hp),
              hF1.1, hF1.2,
              fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL'),
              fun hZ hNP hNU => by
                have hz := hZ0 hZ hNP hNU
                refine ⟨hC1.1.trans hz.1, ?_⟩
                rcases hC1.2 with hEq | hNone
                · exact hEq.trans hz.2
                · exact hNone⟩
          | packed st =>
            let op := BridgedQueueOp.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st)
            have hC1 := stepPciBridgedQueueOp_preserves_cfg_props pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op
            have hF1 := stepPciBridgedQueueOp_features_unchanged pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op
            refine ⟨by rw [hC1.1]; exact hCP0.1,
              (fun pcs hp => by
                rcases hC1.2 with hEq | hNone
                · rw [hEq] at hp; exact hCP0.2 pcs hp
                · rw [hNone] at hp; cases hp),
              hF1.1, hF1.2,
              fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL'),
              fun hZ hNP hNU => by
                have hz := hZ0 hZ hNP hNU
                refine ⟨hC1.1.trans hz.1, ?_⟩
                rcases hC1.2 with hEq | hNone
                · exact hEq.trans hz.2
                · exact hNone⟩
    | deviceCompleteSuspend succeeded =>
      dsimp only; split
      · have hFSt : t'.featuresLocked = bs.transport.featuresLocked ∧ t'.driverFeatures = bs.transport.driverFeatures := by
          unfold stepPci at hOut; dsimp only at hOut; split at hOut
          · cases succeeded
            · simp only [Bool.false_eq_true, ↓reduceIte] at hOut; cases hOut
              unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
            · simp only [↓reduceIte] at hOut; cases hOut; exact ⟨rfl, rfl⟩
          · cases hOut
        exact ⟨hLen, hPend, hFSt.1.symm, hFSt.2.symm, fun _ _ => rfl, fun hZ hNP _ => ⟨hZ, hNP⟩⟩
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
    | completeQueueReset _ | readCommon _ _ | readIsr | readDeviceConfig _ _ | writeDeviceConfig _ _ _
    | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset | deviceCompleteResume _ =>
      exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩

private theorem stepMmioBridged_preserves_cfg_and_feats
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (act : MmioAction) (memAvailIdx : Option UInt16) (minLen : Nat)
    (hLen : minLen ≤ bs.transport.configSpace.bytes.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → minLen ≤ pcs.bytes.length) :
    let (b', _, _) := stepMmioBridged mmioCfg pol bs act memAvailIdx
    minLen ≤ b'.transport.configSpace.bytes.length ∧
    (∀ pcs, b'.transport.pendingConfigSpace = some pcs → minLen ≤ pcs.bytes.length) ∧
    b'.transport.featuresLocked = (stepMmio mmioCfg bs.transport act).state.featuresLocked ∧
    b'.transport.driverFeatures = (stepMmio mmioCfg bs.transport act).state.driverFeatures ∧
    (bs.transport.featuresLocked = true → b'.transport.featuresLocked = true →
      b'.transport.driverFeatures = bs.transport.driverFeatures) ∧
    (bs.transport.configSpace = { bytes := [], generation := 0 } →
      bs.transport.pendingConfigSpace = none →
      (∀ off bs0, act ≠ .deviceUpdateConfig off bs0) →
      b'.transport.configSpace = { bytes := [], generation := 0 } ∧
      b'.transport.pendingConfigSpace = none) := by
  have hCP0 := stepMmio_preserves_cfgLen_and_pending mmioCfg bs.transport act minLen hLen hPend
  have hDF0 := stepMmio_locked_preserves_driverFeatures mmioCfg bs.transport act
  have hZ0 := stepMmio_preserves_zero_cfg mmioCfg bs.transport act
  unfold stepMmioBridged
  cases hOut : stepMmio mmioCfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hCP0 hDF0 hZ0; dsimp only [MmioStepOutcome.state] at hCP0 hDF0 hZ0
    exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
  | ok t' =>
    rw [hOut] at hCP0 hDF0 hZ0; dsimp only [MmioStepOutcome.state] at hCP0 hDF0 hZ0
    cases act with
    | writeReg offset width val =>
      dsimp only; split
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
      · split
        · cases t'.queues[bs.transport.queueSelect]? <;> exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
        · split
          · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
          · split
            · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
            · split
              · let qIdx := if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                    (decodeDriverNotify32 (val % U32_MOD)).vqId else val % U32_MOD
                cases lookupActiveQueue bs.activeQueues qIdx with
                | none => exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
                | some aq =>
                  cases aq with
                  | split st =>
                    let op := BridgedQueueOp.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st memAvailIdx)
                    have hC1 := stepMmioBridgedQueueOp_preserves_cfg_props mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op
                    have hF1 := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op
                    refine ⟨by rw [hC1.1]; exact hCP0.1,
                      (fun pcs hp => by
                        rcases hC1.2 with hEq | hNone
                        · rw [hEq] at hp; exact hCP0.2 pcs hp
                        · rw [hNone] at hp; cases hp),
                      hF1.1, hF1.2,
                      fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL'),
                      fun hZ hNP hNU => by
                        have hz := hZ0 hZ hNP hNU
                        refine ⟨hC1.1.trans hz.1, ?_⟩
                        rcases hC1.2 with hEq | hNone
                        · exact hEq.trans hz.2
                        · exact hNone⟩
                  | packed st =>
                    let op := BridgedQueueOp.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st)
                    have hC1 := stepMmioBridgedQueueOp_preserves_cfg_props mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op
                    have hF1 := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op
                    refine ⟨by rw [hC1.1]; exact hCP0.1,
                      (fun pcs hp => by
                        rcases hC1.2 with hEq | hNone
                        · rw [hEq] at hp; exact hCP0.2 pcs hp
                        · rw [hNone] at hp; cases hp),
                      hF1.1, hF1.2,
                      fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL'),
                      fun hZ hNP hNU => by
                        have hz := hZ0 hZ hNP hNU
                        refine ⟨hC1.1.trans hz.1, ?_⟩
                        rcases hC1.2 with hEq | hNone
                        · exact hEq.trans hz.2
                        · exact hNone⟩
              · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
    | deviceCompleteSuspend succeeded =>
      dsimp only; split
      · have hFSt : t'.featuresLocked = bs.transport.featuresLocked ∧ t'.driverFeatures = bs.transport.driverFeatures := by
          unfold stepMmio at hOut; dsimp only at hOut; split at hOut
          · cases succeeded <;> (cases hOut; exact ⟨rfl, rfl⟩)
          · cases hOut
        exact ⟨hLen, hPend, hFSt.1.symm, hFSt.2.symm, fun _ _ => rfl, fun hZ hNP _ => ⟨hZ, hNP⟩⟩
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩
    | completeQueueReset _ | readReg _ _ | deviceSignalUsed _ | deviceUpdateConfig _ _
    | deviceSignalNeedsReset | deviceCompleteResume _ =>
      exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0, hZ0⟩

/-! ### Initial State & Trace Invariant Preservation (`VirtioPciInv`, `VirtioMmioInv`) -/

/-- **Universal PCI Initial-State Invariant**: `initVirtioPciState` satisfies `VirtioPciInv` for
    EVERY lawful device and valid `(cfg, pciCfg)` pair (§2.4, §2.5, §4.1, §5). -/
theorem initVirtioPciState_inv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hPci : d.pciConfigValid cfg pciCfg = true) :
    VirtioPciInv d inv cfg pciCfg (initVirtioPciState d cfg pciCfg mem) := by
  have hProp := (VirtioDeviceSpec.pciConfigValid_iff hLaw cfg pciCfg).mp hPci
  have hCfg := hProp.config_valid
  have hProfValid : d.profile.pciConfigValid pciCfg = true :=
    (DeviceProfile.pciConfigValid_iff d.profile pciCfg).mpr hProp.profile_pci_ok
  have hMin : d.profile.minConfigSpaceSize ≤ pciCfg.configSpaceSize :=
    hProp.profile_pci_ok.config_min_size
  have hNoEx : d.profile.hasConfigSpace = true ∨ pciCfg.configSpaceSize = 0 :=
    hProp.profile_pci_ok.no_extra_config
  have hBytesLen : (d.initConfigBytes cfg pciCfg.configSpaceSize).length = pciCfg.configSpaceSize :=
    hLaw.initConfigBytes_length cfg pciCfg.configSpaceSize hCfg hMin hNoEx
  refine ⟨hCfg, hPci, ?_, hLaw.initState_inv cfg hCfg, ?_, ?_, ?_, ?_⟩
  · have hD0 := initPciDeviceState_inv (d.protocol cfg) pciCfg mem (by rw [hLaw.protocol_profile_eq]; exact hProfValid)
    exact hD0
  · dsimp only [initVirtioPciState]
    rw [hBytesLen]; exact hMin
  · intro pcs hp
    simp [initVirtioPciState, initPciDeviceState, initPciBridgedState, initPciState] at hp
  · intro hNoCfg
    have hSz0 : pciCfg.configSpaceSize = 0 := by
      rcases hNoEx with hT | hZ
      · simp [hNoCfg] at hT
      · exact hZ
    have hEmpty : d.initConfigBytes cfg pciCfg.configSpaceSize = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hBytesLen, hSz0])
    refine ⟨?_, rfl⟩
    simp [initVirtioPciState, initPciDeviceState, initPciBridgedState, initPciState,
      ConfigSpaceState.init, hEmpty]
  · intro hL
    simp [initVirtioPciState, initPciDeviceState, initPciBridgedState, initPciState] at hL

/-- **Universal MMIO Initial-State Invariant**: `initVirtioMmioState` satisfies `VirtioMmioInv` for
    EVERY lawful device and valid `(cfg, mmioCfg)` pair (§2.4, §2.5, §4.2, §5). -/
theorem initVirtioMmioState_inv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hMmio : d.mmioConfigValid cfg mmioCfg = true) :
    VirtioMmioInv d inv cfg mmioCfg (initVirtioMmioState d cfg mmioCfg mem) := by
  have hProp := (VirtioDeviceSpec.mmioConfigValid_iff hLaw cfg mmioCfg).mp hMmio
  have hCfg := hProp.config_valid
  have hProfValid : d.profile.mmioConfigValid mmioCfg = true :=
    (DeviceProfile.mmioConfigValid_iff d.profile mmioCfg).mpr hProp.profile_mmio_ok
  have hMin : d.profile.minConfigSpaceSize ≤ mmioCfg.configSpaceSize :=
    hProp.profile_mmio_ok.config_min_size
  have hNoEx : d.profile.hasConfigSpace = true ∨ mmioCfg.configSpaceSize = 0 :=
    hProp.profile_mmio_ok.no_extra_config
  have hBytesLen : (d.initConfigBytes cfg mmioCfg.configSpaceSize).length = mmioCfg.configSpaceSize :=
    hLaw.initConfigBytes_length cfg mmioCfg.configSpaceSize hCfg hMin hNoEx
  refine ⟨hCfg, hMmio, ?_, hLaw.initState_inv cfg hCfg, ?_, ?_, ?_, ?_⟩
  · exact initMmioDeviceState_inv (d.protocol cfg) mmioCfg mem (by rw [hLaw.protocol_profile_eq]; exact hProfValid)
  · dsimp only [initVirtioMmioState]
    rw [hBytesLen]; exact hMin
  · intro pcs hp
    simp [initVirtioMmioState, initMmioDeviceState, initMmioBridgedState, initMmioState] at hp
  · intro hNoCfg
    have hSz0 : mmioCfg.configSpaceSize = 0 := by
      rcases hNoEx with hT | hZ
      · simp [hNoCfg] at hT
      · exact hZ
    have hEmpty : d.initConfigBytes cfg mmioCfg.configSpaceSize = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hBytesLen, hSz0])
    refine ⟨?_, rfl⟩
    simp [initVirtioMmioState, initMmioDeviceState, initMmioBridgedState, initMmioState,
      ConfigSpaceState.init, hEmpty]
  · intro hL
    simp [initVirtioMmioState, initMmioDeviceState, initMmioBridgedState, initMmioState] at hL

private theorem stepPciDevice_preserves_virtioInv_transport {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (tAct : PciAction) (memAvailIdx : Option UInt16) :
    VirtioPciInv d inv cfg pciCfg
      (stepPciDevice (d.protocol cfg) pciCfg pol ds (.transport tAct memAvailIdx)).1 := by
  have hD1 := stepPciDevice_preserves_inv (d.protocol cfg) pciCfg pol hInv.2.2.1 (.transport tAct memAvailIdx)
  have hB := stepPciBridged_preserves_cfg_and_feats pciCfg pol ds.bridged tAct memAvailIdx
    d.profile.minConfigSpaceSize hInv.2.2.2.2.1 hInv.2.2.2.2.2.1
  unfold stepPciDevice at hD1 ⊢; dsimp only at hD1 ⊢
  refine ite_bool_imp_generic _ _ _
    (fun x : PciDeviceState St × PciDeviceStepResult => PciDeviceInv (d.protocol cfg) pciCfg x.1)
    (fun x : PciDeviceState St × PciDeviceStepResult => VirtioPciInv d inv cfg pciCfg x.1) hD1 ?_ ?_
  · intro _ _; cases tAct <;> exact hInv
  · intro hNotBlockedZeroCfg hD2
    refine ite_bool_imp_generic _ _ _
      (fun x : PciDeviceState St × PciDeviceStepResult => PciDeviceInv (d.protocol cfg) pciCfg x.1)
      (fun x : PciDeviceState St × PciDeviceStepResult => VirtioPciInv d inv cfg pciCfg x.1) hD2 ?_ ?_
    · intro _ _; exact hInv
    · intro _ hD3
      have hNotUpdWhenNoCfg : d.profile.hasConfigSpace = false →
          ∀ off bs0, tAct ≠ .deviceUpdateConfig off bs0 := by
        intro hNoCfg off bs0 hEq
        subst hEq
        have hProfEq := hLaw.protocol_profile_eq cfg
        simp [hProfEq, hNoCfg] at hNotBlockedZeroCfg
      refine ⟨hInv.1, hInv.2.1, hD3, ?_, hB.1, hB.2.1, ?_, ?_⟩
      · cases hOut : (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).2.1 with
        | ok _ =>
          cases tAct with
          | writeCommon offset width val =>
            dsimp only; split
            · exact hLaw.onReset_preserves_inv cfg ds.devState hInv.1 hInv.2.2.2.1
            · split
              · exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).1
              · exact hInv.2.2.2.1
          | completeQueueReset qIdx =>
            exact (hLaw.onQueueReset_preserves_inv cfg qIdx ds.devState hInv.1 hInv.2.2.2.1).1
          | _ => exact hInv.2.2.2.1
        | readOk _ _ | featuresRejected _ | rejected _ _ => exact hInv.2.2.2.1
      · intro hNoCfg
        have hZPrev := hInv.2.2.2.2.2.2.1 hNoCfg
        exact hB.2.2.2.2.2 hZPrev.1 hZPrev.2 (hNotUpdWhenNoCfg hNoCfg)
      · intro hLockNow
        dsimp only at hLockNow ⊢
        cases hWas : ds.bridged.transport.featuresLocked with
        | true =>
          have hDfEq : (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).1.transport.driverFeatures =
              ds.bridged.transport.driverFeatures := hB.2.2.2.2.1 hWas hLockNow
          cases hOut : (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).2.1 with
          | ok t' =>
            cases tAct with
            | writeCommon offset width val =>
              dsimp only; split
              · rename_i hRst
                simp only [Bool.and_eq_true, beq_iff_eq] at hRst
                rcases hRst with ⟨⟨rfl, rfl⟩, rfl⟩
                have hT0 := (T_pci_reset_complete pciCfg ds.bridged.transport).1
                have hFL : (stepPciBridged pciCfg pol ds.bridged (.writeCommon PCI_COMMON_STATUS 1 0)
                    memAvailIdx).1.transport.featuresLocked = false :=
                  hB.2.2.1.trans (by rw [hT0]; simp [PciStepOutcome.state, resetPciState, initPciState])
                rw [hFL] at hLockNow; cases hLockNow
              · split
                · exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).2
                · rw [hDfEq]; exact hInv.2.2.2.2.2.2.2 hWas
            | completeQueueReset qIdx =>
              rw [hDfEq]
              exact (hLaw.onQueueReset_preserves_inv cfg qIdx ds.devState hInv.1 hInv.2.2.2.1).2 _
                (hInv.2.2.2.2.2.2.2 hWas)
            | _ => rw [hDfEq]; exact hInv.2.2.2.2.2.2.2 hWas
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            rw [hDfEq]; exact hInv.2.2.2.2.2.2.2 hWas
        | false =>
          have hNowSt : (stepPci pciCfg ds.bridged.transport tAct).state.featuresLocked = true :=
            hB.2.2.1.symm.trans hLockNow
          cases tAct with
          | writeCommon offset width val =>
            have ⟨hOff, hW, hVne⟩ := pciWriteCommon_featuresLocked_transition_is_status pciCfg
              ds.bridged.transport offset width val hWas hNowSt
            subst hOff; subst hW
            have hStFok : ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val = STATUS_INIT_FEATURES_OK ∧
                (stepPciBridged pciCfg pol ds.bridged (.writeCommon PCI_COMMON_STATUS 1 val) memAvailIdx).2.1 =
                  .ok (stepPci pciCfg ds.bridged.transport (.writeCommon PCI_COMMON_STATUS 1 val)).state := by
              unfold stepPci stepPciWriteCommon at hNowSt
              simp only [PCI_COMMON_STATUS] at hNowSt
              cases hVal : validateStatusWrite ds.bridged.transport.status val
                  (deviceOfferedFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap &&
                   driverAcceptedFeaturesValid .pci pciCfg.offeredFeatures ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap)
                  (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) with
              | reset =>
                rw [hVal] at hNowSt; simp [PciStepOutcome.state, resetPciState, initPciState] at hNowSt
              | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ =>
                rw [hVal] at hNowSt; simp [PciStepOutcome.state, hWas] at hNowSt
              | advanced nextStatus =>
                rw [hVal] at hNowSt; simp only [PciStepOutcome.state, hWas, Bool.false_or] at hNowSt
                rcases validateStatusWrite_advanced_fok_cases _ _ _ _ _ hVal hNowSt with ⟨hD, hV⟩ | hF
                · refine ⟨hD, hV, ?_⟩
                  unfold stepPciBridged
                  have hStep : stepPci pciCfg ds.bridged.transport (.writeCommon PCI_COMMON_STATUS 1 val) =
                      .ok ({ ds.bridged.transport with
                        status := nextStatus
                        featuresLocked := ds.bridged.transport.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
                        activated := ds.bridged.transport.activated || statusHasBit nextStatus VIRTIO_STATUS_DRIVER_OK
                        suspendTransition := .none }) := by
                    unfold stepPci stepPciWriteCommon; simp only [PCI_COMMON_STATUS]; rw [hVal]
                  have hNot0 : (val == 0) = false := beq_false_of_ne hVne
                  rw [hStep]
                  simp [PCI_COMMON_STATUS, PCI_COMMON_Q_ENABLE, hNot0]
                  rfl
                · exact absurd (hInv.2.2.1.2.1.1.2.1 (by rw [hF]; decide)) (by simp [hWas])
            rw [hStFok.2.2]
            simp only [hStFok.1, hStFok.2.1, beq_self_eq_true, Bool.and_true, ↓reduceIte]
            exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).2
          | readCommon _ _ =>
            exfalso; unfold stepPci stepPciReadCommon at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
          | readIsr => simp [stepPci, PciStepOutcome.state, hWas] at hNowSt
          | notifyQueue _ _ | readDeviceConfig _ _ | writeDeviceConfig _ _ _ =>
            exfalso; unfold stepPci at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
          | deviceUpdateConfig _ _ | deviceSignalNeedsReset | deviceCompleteSuspend _ | deviceCompleteResume _ =>
            exfalso
            have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).featuresLocked = s.featuresLocked := by
              intro s; unfold deliverPciConfigIrq; repeat (first | rfl | split)
            unfold stepPci at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hDc, hWas] at hNowSt; done)) | split at hNowSt)
          | deviceSignalUsed _ =>
            exfalso
            have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).featuresLocked = s.featuresLocked := by
              intro s q; unfold deliverPciQueueIrq; repeat (first | rfl | split)
            unfold stepPci at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hDq, hWas] at hNowSt; done)) | split at hNowSt)
          | completeQueueReset _ =>
            exfalso; unfold stepPci at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [PciStepOutcome.state, updatePciQueue_featuresLocked, hWas] at hNowSt; done)) | split at hNowSt)

private theorem stepMmioDevice_preserves_virtioInv_transport {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (tAct : MmioAction) (memAvailIdx : Option UInt16) :
    VirtioMmioInv d inv cfg mmioCfg
      (stepMmioDevice (d.protocol cfg) mmioCfg pol ds (.transport tAct memAvailIdx)).1 := by
  have hProp := (VirtioDeviceSpec.mmioConfigValid_iff hLaw cfg mmioCfg).mp hInv.2.1
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    rw [hProp.profile_mmio_ok.device_id_match]; exact hProp.profile_mmio_ok.valid_device_id
  have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevNe
  have hD1 := stepMmioDevice_preserves_inv (d.protocol cfg) mmioCfg pol hInv.2.2.1 (.transport tAct memAvailIdx)
  have hB := stepMmioBridged_preserves_cfg_and_feats mmioCfg pol ds.bridged tAct memAvailIdx
    d.profile.minConfigSpaceSize hInv.2.2.2.2.1 hInv.2.2.2.2.2.1
  unfold stepMmioDevice at hD1 ⊢; dsimp only at hD1 ⊢
  refine ite_bool_imp_generic _ _ _
    (fun x : MmioDeviceState St × MmioDeviceStepResult => MmioDeviceInv (d.protocol cfg) mmioCfg x.1)
    (fun x : MmioDeviceState St × MmioDeviceStepResult => VirtioMmioInv d inv cfg mmioCfg x.1) hD1 ?_ ?_
  · intro _ _; cases tAct <;> exact hInv
  · intro hNotBlockedZeroCfg hD2
    refine ite_bool_imp_generic _ _ _
      (fun x : MmioDeviceState St × MmioDeviceStepResult => MmioDeviceInv (d.protocol cfg) mmioCfg x.1)
      (fun x : MmioDeviceState St × MmioDeviceStepResult => VirtioMmioInv d inv cfg mmioCfg x.1) hD2 ?_ ?_
    · intro _ _; exact hInv
    · intro _ hD3
      have hNotUpdWhenNoCfg : d.profile.hasConfigSpace = false →
          ∀ off bs0, tAct ≠ .deviceUpdateConfig off bs0 := by
        intro hNoCfg off bs0 hEq
        subst hEq
        have hProfEq := hLaw.protocol_profile_eq cfg
        simp [hProfEq, hNoCfg] at hNotBlockedZeroCfg
      refine ⟨hInv.1, hInv.2.1, hD3, ?_, hB.1, hB.2.1, ?_, ?_⟩
      · cases hOut : (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).2.1 with
        | ok _ =>
          cases tAct with
          | writeReg offset width val =>
            dsimp only; split
            · exact hLaw.onReset_preserves_inv cfg ds.devState hInv.1 hInv.2.2.2.1
            · split
              · exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).1
              · split
                · exact (hLaw.onQueueReset_preserves_inv cfg _ ds.devState hInv.1 hInv.2.2.2.1).1
                · exact hInv.2.2.2.1
          | completeQueueReset qIdx =>
            exact (hLaw.onQueueReset_preserves_inv cfg qIdx ds.devState hInv.1 hInv.2.2.2.1).1
          | _ => exact hInv.2.2.2.1
        | readOk _ _ | featuresRejected _ | rejected _ _ => exact hInv.2.2.2.1
      · intro hNoCfg
        have hZPrev := hInv.2.2.2.2.2.2.1 hNoCfg
        exact hB.2.2.2.2.2 hZPrev.1 hZPrev.2 (hNotUpdWhenNoCfg hNoCfg)
      · intro hLockNow
        dsimp only at hLockNow ⊢
        cases hWas : ds.bridged.transport.featuresLocked with
        | true =>
          have hDfEq : (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).1.transport.driverFeatures =
              ds.bridged.transport.driverFeatures := hB.2.2.2.2.1 hWas hLockNow
          cases hOut : (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).2.1 with
          | ok t' =>
            cases tAct with
            | writeReg offset width val =>
              dsimp only; split
              · rename_i hRst
                simp only [Bool.and_eq_true, beq_iff_eq] at hRst
                rcases hRst with ⟨⟨rfl, rfl⟩, hV0⟩
                have hR0 := validateStatusWrite_zero_always_resets ds.bridged.transport.status
                  (deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps &&
                   driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps)
                  (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND)
                have hSt0 : (stepMmio mmioCfg ds.bridged.transport (.writeReg MMIO_REG_STATUS 4 val)).state.featuresLocked = false := by
                  unfold stepMmio stepMmioWrite
                  simp [hPhF, MMIO_REG_STATUS, MMIO_REG_CONFIG_BASE, hV0, hR0,
                    MmioStepOutcome.state, resetMmioState, initMmioState]
                have hFL : (stepMmioBridged mmioCfg pol ds.bridged (.writeReg MMIO_REG_STATUS 4 val)
                    memAvailIdx).1.transport.featuresLocked = false :=
                  hB.2.2.1.trans hSt0
                rw [hFL] at hLockNow; cases hLockNow
              · split
                · exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).2
                · split
                  · rw [hDfEq]
                    exact (hLaw.onQueueReset_preserves_inv cfg _ ds.devState hInv.1 hInv.2.2.2.1).2 _
                      (hInv.2.2.2.2.2.2.2 hWas)
                  · rw [hDfEq]; exact hInv.2.2.2.2.2.2.2 hWas
            | completeQueueReset qIdx =>
              rw [hDfEq]
              exact (hLaw.onQueueReset_preserves_inv cfg qIdx ds.devState hInv.1 hInv.2.2.2.1).2 _
                (hInv.2.2.2.2.2.2.2 hWas)
            | _ => rw [hDfEq]; exact hInv.2.2.2.2.2.2.2 hWas
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            rw [hDfEq]; exact hInv.2.2.2.2.2.2.2 hWas
        | false =>
          have hNowSt : (stepMmio mmioCfg ds.bridged.transport tAct).state.featuresLocked = true :=
            hB.2.2.1.symm.trans hLockNow
          cases tAct with
          | writeReg offset width val =>
            have ⟨hOff, hW, hVne⟩ := mmioWrite_featuresLocked_transition_is_status mmioCfg
              ds.bridged.transport offset width val hWas hNowSt
            subst hOff; subst hW
            have hStFok : ds.bridged.transport.status = STATUS_INIT_DRIVER ∧
                val % U32_MOD = STATUS_INIT_FEATURES_OK ∧
                (stepMmioBridged mmioCfg pol ds.bridged (.writeReg MMIO_REG_STATUS 4 val) memAvailIdx).2.1 =
                  .ok (stepMmio mmioCfg ds.bridged.transport (.writeReg MMIO_REG_STATUS 4 val)).state := by
              unfold stepMmio stepMmioWrite at hNowSt
              simp only [hPhF, MMIO_REG_STATUS, MMIO_REG_CONFIG_BASE, Bool.false_eq_true, ↓reduceIte] at hNowSt
              cases hVal : validateStatusWrite ds.bridged.transport.status (val % U32_MOD)
                  (deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps &&
                   driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps)
                  (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) with
              | reset =>
                rw [hVal] at hNowSt; simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hNowSt
              | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ =>
                rw [hVal] at hNowSt; simp [MmioStepOutcome.state, hWas] at hNowSt
              | advanced nextStatus =>
                rw [hVal] at hNowSt; simp only [MmioStepOutcome.state, hWas, Bool.false_or] at hNowSt
                rcases validateStatusWrite_advanced_fok_cases _ _ _ _ _ hVal hNowSt with ⟨hD, hV⟩ | hF
                · refine ⟨hD, hV, ?_⟩
                  unfold stepMmioBridged
                  have hStep : stepMmio mmioCfg ds.bridged.transport (.writeReg MMIO_REG_STATUS 4 val) =
                      .ok ({ ds.bridged.transport with
                        status := nextStatus
                        featuresLocked := ds.bridged.transport.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
                        activated := ds.bridged.transport.activated || statusHasBit nextStatus VIRTIO_STATUS_DRIVER_OK
                        suspendTransition := .none }) := by
                    unfold stepMmio stepMmioWrite
                    simp [hPhF, MMIO_REG_STATUS, MMIO_REG_CONFIG_BASE, hVal]
                  have hNot0 : (val % U32_MOD == 0) = false := beq_false_of_ne hVne
                  have hNotQ : isMmioQueueConfigOffset 112 = false := by decide
                  rw [hStep]
                  simp [hNotQ, MMIO_REG_STATUS, MMIO_REG_QUEUE_READY, MMIO_REG_QUEUE_NOTIFY, hNot0]
                  rfl
                · exact absurd (hInv.2.2.1.2.1.1.2.1 (by rw [hF]; decide)) (by simp [hWas])
            rw [hStFok.2.2]
            simp only [hStFok.1, hStFok.2.1, beq_self_eq_true, Bool.and_true, ↓reduceIte]
            exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).2
          | readReg _ _ =>
            exfalso; unfold stepMmio stepMmioRead at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [MmioStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
          | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
          | completeQueueReset _ | deviceCompleteSuspend _ | deviceCompleteResume _ =>
            exfalso; unfold stepMmio at hNowSt; dsimp only at hNowSt
            repeat (first | contradiction | (focus (simp [MmioStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)

/-- **Universal Single-Step PCI Invariant Preservation**:
    EVERY `stepVirtioPci` step preserves `VirtioPciInv` for EVERY lawful Chapter 5 device. -/
theorem stepVirtioPci_preserves_inv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (act : PciDeviceAction) :
    VirtioPciInv d inv cfg pciCfg (stepVirtioPci d cfg pciCfg pol ds act).1 := by
  have hProp := (VirtioDeviceSpec.pciConfigValid_iff hLaw cfg pciCfg).mp hInv.2.1
  cases act with
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_virtioInv hLaw cfg pciCfg pol hInv qAct
  | transport tAct memAvailIdx =>
    have hSub := stepPciDevice_preserves_virtioInv_transport hLaw cfg pciCfg pol hInv tAct memAvailIdx
    cases tAct with
    | writeDeviceConfig offset width val =>
      unfold stepVirtioPci; dsimp only
      cases hCW : d.onConfigWrite cfg pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState offset width val with
      | delegateTransport => exact hSub
      | rejectReadOnly | rejectNotAllowed | rejectOutOfBounds => exact hInv
      | handled dev' newBytes? =>
        have hWInv := hLaw.onConfigWrite_preserves_inv cfg pciCfg.offeredFeatures
          ds.bridged.transport.driverFeatures ds.bridged.transport.status
          ds.bridged.transport.configSpace ds.devState offset width val dev' newBytes?
          hInv.1 hInv.2.2.2.1 hCW
        cases newBytes? with
        | none =>
          refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hWInv.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
            hInv.2.2.2.2.2.2.1, fun hL => hWInv.2.1 (hInv.2.2.2.2.2.2.2 hL)⟩
        | some bs =>
          have hBsLen : bs.length = ds.bridged.transport.configSpace.bytes.length := hWInv.2.2 bs rfl
          refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hWInv.1,
            by rw [hBsLen]; exact hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
            fun hNoCfg => False.elim (hLaw.onConfigWrite_empty_config_not_handled
              cfg pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
              ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState
              offset width val (Or.inl hNoCfg) dev' (some bs) hCW),
            fun hL => hWInv.2.1 (hInv.2.2.2.2.2.2.2 hL)⟩
    | writeCommon offset width val =>
      unfold stepVirtioPci; dsimp only
      split
      · rename_i hRst
        cases hRes : (stepPciDevice (d.protocol cfg) pciCfg pol ds
            (.transport (.writeCommon offset width val) memAvailIdx)).2 with
        | queueStep _ => exact hSub
        | transportStep tOut kOut =>
          cases tOut with
          | ok _ =>
            have hBytesLen := hLaw.initConfigBytes_length cfg pciCfg.configSpaceSize hInv.1
              hProp.profile_pci_ok.config_min_size hProp.profile_pci_ok.no_extra_config
            refine ⟨hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.1,
              by dsimp only; rw [hBytesLen]; exact hProp.profile_pci_ok.config_min_size,
              hSub.2.2.2.2.2.1,
              fun hNoCfg => by
                have hSz0 : pciCfg.configSpaceSize = 0 := by
                  rcases hProp.profile_pci_ok.no_extra_config with hT | hZ
                  · simp [hNoCfg] at hT
                  · exact hZ
                have hEmpty : d.initConfigBytes cfg pciCfg.configSpaceSize = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [hBytesLen, hSz0])
                have hSubZ := hSub.2.2.2.2.2.2.1 hNoCfg
                refine ⟨?_, hSubZ.2⟩
                dsimp only; rw [hSubZ.1, hEmpty],
              hSub.2.2.2.2.2.2.2⟩
          | readOk _ _ | featuresRejected _ | rejected _ _ => exact hSub
      · split
        · rename_i hNotRst hFokCond
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hFokCond
          have hOff : offset = PCI_COMMON_STATUS := hFokCond.1.1.1.1
          have hWasFalse : ds.bridged.transport.featuresLocked = false := hFokCond.2
          have hEmpty0 : ds.bridged.activeQueues = [] := by
            cases hAq : ds.bridged.activeQueues with
            | nil => rfl
            | cons p rest =>
              have hL := (hInv.2.2.1.2.1.2.1 p (by simp [hAq])).1
              simp [hWasFalse] at hL
          have hEmpty1 : (stepPciDevice (d.protocol cfg) pciCfg pol ds
              (.transport (.writeCommon offset width val) memAvailIdx)).1.bridged.activeQueues = [] := by
            unfold stepPciDevice; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · exact hEmpty0
            · unfold stepPciBridged
              cases stepPci pciCfg ds.bridged.transport (.writeCommon offset width val) with
              | readOk _ _ | featuresRejected _ | rejected _ _ => exact hEmpty0
              | ok _ =>
                have hNotEn : (offset == PCI_COMMON_Q_ENABLE && width == 2 && val == 1) = false := by
                  rw [hOff]; simp [PCI_COMMON_STATUS, PCI_COMMON_Q_ENABLE]
                simp only [hNotRst, hNotEn, Bool.false_eq_true, ↓reduceIte]
                exact hEmpty0
          cases hRes : (stepPciDevice (d.protocol cfg) pciCfg pol ds
              (.transport (.writeCommon offset width val) memAvailIdx)).2 with
          | queueStep _ => exact hSub
          | transportStep tOut kOut =>
            cases tOut with
            | ok _ =>
              exact ⟨hSub.1, hSub.2.1, pciDeviceInv_narrowQueues hLaw cfg pciCfg hSub.2.2.1 hEmpty1,
                hSub.2.2.2.1, hSub.2.2.2.2.1, hSub.2.2.2.2.2.1, hSub.2.2.2.2.2.2.1, hSub.2.2.2.2.2.2.2⟩
            | readOk _ _ | featuresRejected _ | rejected _ _ => exact hSub
        · exact hSub
    | readCommon _ _ | readIsr | notifyQueue _ _ | readDeviceConfig _ _ | deviceUpdateConfig _ _
    | deviceSignalUsed _ | deviceSignalNeedsReset | completeQueueReset _
    | deviceCompleteSuspend _ | deviceCompleteResume _ =>
      exact hSub

/-- **Universal Multi-Step PCI Trace Invariant Preservation**:
    EVERY arbitrary trace of `PciDeviceAction`s preserves `VirtioPciInv` for EVERY lawful device. -/
theorem T_virtioDevice_pci_trace_preserves_inv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction)
    (hInv : VirtioPciInv d inv cfg pciCfg ds) :
    VirtioPciInv d inv cfg pciCfg (runVirtioPciTrace d cfg pciCfg pol ds acts).1 := by
  have hFold : ∀ (xs : List PciDeviceAction) (cur : PciDeviceState St) (acc : List PciDeviceStepResult),
      VirtioPciInv d inv cfg pciCfg cur →
      VirtioPciInv d inv cfg pciCfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepVirtioPci d cfg pciCfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepVirtioPci_preserves_inv hLaw cfg pciCfg pol h a)
  exact hFold acts ds [] hInv

/-- **Universal Single-Step MMIO Invariant Preservation**:
    EVERY `stepVirtioMmio` step preserves `VirtioMmioInv` for EVERY lawful Chapter 5 device. -/
theorem stepVirtioMmio_preserves_inv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (act : MmioDeviceAction) :
    VirtioMmioInv d inv cfg mmioCfg (stepVirtioMmio d cfg mmioCfg pol ds act).1 := by
  have hProp := (VirtioDeviceSpec.mmioConfigValid_iff hLaw cfg mmioCfg).mp hInv.2.1
  cases act with
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_virtioInv hLaw cfg mmioCfg pol hInv qAct
  | transport tAct memAvailIdx =>
    have hSub := stepMmioDevice_preserves_virtioInv_transport hLaw cfg mmioCfg pol hInv tAct memAvailIdx
    cases tAct with
    | writeReg offset width val =>
      unfold stepVirtioMmio; dsimp only
      split
      · split
        · exact hInv
        · cases hCW : d.onConfigWrite cfg mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
              ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState
              (offset - MMIO_REG_CONFIG_BASE) width val with
          | delegateTransport => exact hSub
          | rejectReadOnly | rejectNotAllowed | rejectOutOfBounds => exact hInv
          | handled dev' newBytes? =>
            have hWInv := hLaw.onConfigWrite_preserves_inv cfg mmioCfg.offeredFeatures
              ds.bridged.transport.driverFeatures ds.bridged.transport.status
              ds.bridged.transport.configSpace ds.devState (offset - MMIO_REG_CONFIG_BASE) width val
              dev' newBytes? hInv.1 hInv.2.2.2.1 hCW
            cases newBytes? with
            | none =>
              refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hWInv.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
                hInv.2.2.2.2.2.2.1, fun hL => hWInv.2.1 (hInv.2.2.2.2.2.2.2 hL)⟩
            | some bs =>
              have hBsLen : bs.length = ds.bridged.transport.configSpace.bytes.length := hWInv.2.2 bs rfl
              refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, hWInv.1,
                by rw [hBsLen]; exact hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
                fun hNoCfg => False.elim (hLaw.onConfigWrite_empty_config_not_handled
                  cfg mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
                  ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState
                  (offset - MMIO_REG_CONFIG_BASE) width val (Or.inl hNoCfg) dev' (some bs) hCW),
                fun hL => hWInv.2.1 (hInv.2.2.2.2.2.2.2 hL)⟩
      · split
        · cases hRes : (stepMmioDevice (d.protocol cfg) mmioCfg pol ds
              (.transport (.writeReg offset width val) memAvailIdx)).2 with
          | queueStep _ => exact hSub
          | transportStep tOut kOut =>
            cases tOut with
            | ok _ =>
              have hBytesLen := hLaw.initConfigBytes_length cfg mmioCfg.configSpaceSize hInv.1
                hProp.profile_mmio_ok.config_min_size hProp.profile_mmio_ok.no_extra_config
              refine ⟨hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.1,
                by dsimp only; rw [hBytesLen]; exact hProp.profile_mmio_ok.config_min_size,
                hSub.2.2.2.2.2.1,
                fun hNoCfg => by
                  have hSz0 : mmioCfg.configSpaceSize = 0 := by
                    rcases hProp.profile_mmio_ok.no_extra_config with hT | hZ
                    · simp [hNoCfg] at hT
                    · exact hZ
                  have hEmpty : d.initConfigBytes cfg mmioCfg.configSpaceSize = [] :=
                    List.eq_nil_of_length_eq_zero (by rw [hBytesLen, hSz0])
                  have hSubZ := hSub.2.2.2.2.2.2.1 hNoCfg
                  refine ⟨?_, hSubZ.2⟩
                  dsimp only; rw [hSubZ.1, hEmpty],
                hSub.2.2.2.2.2.2.2⟩
            | readOk _ _ | featuresRejected _ | rejected _ _ => exact hSub
        · split
          · rename_i hNotCfg hNotRst hFokCond
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hFokCond
            have hOff : offset = MMIO_REG_STATUS := hFokCond.1.1.1.1
            have hWasFalse : ds.bridged.transport.featuresLocked = false := hFokCond.2
            have hEmpty0 : ds.bridged.activeQueues = [] := by
              cases hAq : ds.bridged.activeQueues with
              | nil => rfl
              | cons p rest =>
                have hL := (hInv.2.2.1.2.1.2.1 p (by simp [hAq])).1
                simp [hWasFalse] at hL
            have hEmpty1 : (stepMmioDevice (d.protocol cfg) mmioCfg pol ds
                (.transport (.writeReg offset width val) memAvailIdx)).1.bridged.activeQueues = [] := by
              unfold stepMmioDevice; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
              split
              · exact hEmpty0
              · unfold stepMmioBridged
                cases stepMmio mmioCfg ds.bridged.transport (.writeReg offset width val) with
                | readOk _ _ | featuresRejected _ | rejected _ _ => exact hEmpty0
                | ok _ =>
                  have hNotReady1 : (offset == MMIO_REG_QUEUE_READY && width == 4 && val % U32_MOD == 1) = false := by
                    rw [hOff]; simp [MMIO_REG_STATUS, MMIO_REG_QUEUE_READY]
                  have hNotReady0 : (offset == MMIO_REG_QUEUE_READY && width == 4 && val % U32_MOD == 0) = false := by
                    rw [hOff]; simp [MMIO_REG_STATUS, MMIO_REG_QUEUE_READY]
                  have hNotQCfg : (isMmioQueueConfigOffset offset && width == 4) = false := by
                    rw [hOff]; simp [MMIO_REG_STATUS, isMmioQueueConfigOffset, MMIO_REG_QUEUE_SIZE,
                      MMIO_REG_QUEUE_DESC_LOW, MMIO_REG_QUEUE_DESC_HIGH, MMIO_REG_QUEUE_DRIVER_LOW,
                      MMIO_REG_QUEUE_DRIVER_HIGH, MMIO_REG_QUEUE_DEVICE_LOW, MMIO_REG_QUEUE_DEVICE_HIGH]
                  have hNotNotif : (offset == MMIO_REG_QUEUE_NOTIFY && width == 4) = false := by
                    rw [hOff]; simp [MMIO_REG_STATUS, MMIO_REG_QUEUE_NOTIFY]
                  simp only [hNotRst, hNotReady1, hNotReady0, hNotQCfg, hNotNotif, Bool.false_eq_true, ↓reduceIte]
                  exact hEmpty0
            cases hRes : (stepMmioDevice (d.protocol cfg) mmioCfg pol ds
                (.transport (.writeReg offset width val) memAvailIdx)).2 with
            | queueStep _ => exact hSub
            | transportStep tOut kOut =>
              cases tOut with
              | ok _ =>
                exact ⟨hSub.1, hSub.2.1, mmioDeviceInv_narrowQueues hLaw cfg mmioCfg hSub.2.2.1 hEmpty1,
                  hSub.2.2.2.1, hSub.2.2.2.2.1, hSub.2.2.2.2.2.1, hSub.2.2.2.2.2.2.1, hSub.2.2.2.2.2.2.2⟩
              | readOk _ _ | featuresRejected _ | rejected _ _ => exact hSub
          · exact hSub
    | readReg _ _ | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
    | completeQueueReset _ | deviceCompleteSuspend _ | deviceCompleteResume _ =>
      exact hSub

/-- **Universal Multi-Step MMIO Trace Invariant Preservation**:
    EVERY arbitrary trace of `MmioDeviceAction`s preserves `VirtioMmioInv` for EVERY lawful device. -/
theorem T_virtioDevice_mmio_trace_preserves_inv {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction)
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds) :
    VirtioMmioInv d inv cfg mmioCfg (runVirtioMmioTrace d cfg mmioCfg pol ds acts).1 := by
  have hFold : ∀ (xs : List MmioDeviceAction) (cur : MmioDeviceState St) (acc : List MmioDeviceStepResult),
      VirtioMmioInv d inv cfg mmioCfg cur →
      VirtioMmioInv d inv cfg mmioCfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepVirtioMmio d cfg mmioCfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepVirtioMmio_preserves_inv hLaw cfg mmioCfg pol h a)
  exact hFold acts ds [] hInv

/-! ## 5. Universal End-to-End Guest-RAM Spatial Confinement (§2.7.5.1, §2.8.15, §4.1, §4.2, §5) -/

/-- **Universal PCI Step Guest-RAM Spatial Confinement**:
    Under `VirtioPciInv`, ANY `PciDeviceAction` leaves every address outside `pciCfg.ram` untouched. -/
theorem T_virtioDevice_pci_step_writes_confined_to_ram {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (act : PciDeviceAction)
    (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (a : Nat) (hOut : ¬ pciCfg.ram.ContainsAddr a) :
    (stepVirtioPci d cfg pciCfg pol ds act).1.mem a = ds.mem a := by
  have hBase := T_pciDevice_step_writes_confined_to_ram (d.protocol cfg) pciCfg pol ds act hInv.2.2.1 a hOut
  cases act with
  | queue qAct => exact hBase
  | transport tAct memAvailIdx =>
    cases tAct with
    | writeDeviceConfig offset width val =>
      unfold stepVirtioPci; dsimp only
      cases d.onConfigWrite cfg pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState offset width val with
      | delegateTransport => exact hBase
      | handled _ newBytes? => cases newBytes? <;> rfl
      | rejectReadOnly | rejectNotAllowed | rejectOutOfBounds => rfl
    | writeCommon offset width val =>
      unfold stepVirtioPci; dsimp only
      split
      · cases (stepPciDevice (d.protocol cfg) pciCfg pol ds (.transport (.writeCommon offset width val) memAvailIdx)).2 with
        | queueStep _ => exact hBase
        | transportStep tOut _ => cases tOut <;> exact hBase
      · split
        · cases (stepPciDevice (d.protocol cfg) pciCfg pol ds (.transport (.writeCommon offset width val) memAvailIdx)).2 with
          | queueStep _ => exact hBase
          | transportStep tOut _ => cases tOut <;> exact hBase
        · exact hBase
    | readCommon _ _ | readIsr | notifyQueue _ _ | readDeviceConfig _ _ | deviceUpdateConfig _ _
    | deviceSignalUsed _ | deviceSignalNeedsReset | completeQueueReset _
    | deviceCompleteSuspend _ | deviceCompleteResume _ =>
      exact hBase

/-- **Universal PCI Multi-Step Trace Guest-RAM Spatial Confinement**. -/
theorem T_virtioDevice_pci_trace_writes_confined_to_ram {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction)
    (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (a : Nat) (hOut : ¬ pciCfg.ram.ContainsAddr a) :
    (runVirtioPciTrace d cfg pciCfg pol ds acts).1.mem a = ds.mem a := by
  have hFold : ∀ (xs : List PciDeviceAction) (cur : PciDeviceState St) (acc : List PciDeviceStepResult),
      VirtioPciInv d inv cfg pciCfg cur → cur.mem a = ds.mem a →
      (xs.foldl (fun (c, l) act =>
        let (c', r) := stepVirtioPci d cfg pciCfg pol c act
        (c', l ++ [r])) (cur, acc)).1.mem a = ds.mem a := by
    intro xs
    induction xs with
    | nil => intro cur acc _ hEq; exact hEq
    | cons act rest ih =>
      intro cur acc hCur hEq
      have hStepMem := T_virtioDevice_pci_step_writes_confined_to_ram cfg pciCfg pol cur act hCur a hOut
      exact ih _ _ (stepVirtioPci_preserves_inv hLaw cfg pciCfg pol hCur act) (hStepMem.trans hEq)
  exact hFold acts ds [] hInv rfl

/-- **Universal MMIO Step Guest-RAM Spatial Confinement**:
    Under `VirtioMmioInv`, ANY `MmioDeviceAction` leaves every address outside `mmioCfg.ram` untouched. -/
theorem T_virtioDevice_mmio_step_writes_confined_to_ram {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (act : MmioDeviceAction)
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (a : Nat) (hOut : ¬ mmioCfg.ram.ContainsAddr a) :
    (stepVirtioMmio d cfg mmioCfg pol ds act).1.mem a = ds.mem a := by
  have hBase := T_mmioDevice_step_writes_confined_to_ram (d.protocol cfg) mmioCfg pol ds act hInv.2.2.1 a hOut
  cases act with
  | queue qAct => exact hBase
  | transport tAct memAvailIdx =>
    cases tAct with
    | writeReg offset width val =>
      unfold stepVirtioMmio; dsimp only
      split
      · split
        · rfl
        · cases d.onConfigWrite cfg mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
              ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState
              (offset - MMIO_REG_CONFIG_BASE) width val with
          | delegateTransport => exact hBase
          | handled _ newBytes? => cases newBytes? <;> rfl
          | rejectReadOnly | rejectNotAllowed | rejectOutOfBounds => rfl
      · split
        · cases (stepMmioDevice (d.protocol cfg) mmioCfg pol ds (.transport (.writeReg offset width val) memAvailIdx)).2 with
          | queueStep _ => exact hBase
          | transportStep tOut _ => cases tOut <;> exact hBase
        · split
          · cases (stepMmioDevice (d.protocol cfg) mmioCfg pol ds (.transport (.writeReg offset width val) memAvailIdx)).2 with
            | queueStep _ => exact hBase
            | transportStep tOut _ => cases tOut <;> exact hBase
          · exact hBase
    | readReg _ _ | deviceSignalUsed _ | deviceUpdateConfig _ _ | deviceSignalNeedsReset
    | completeQueueReset _ | deviceCompleteSuspend _ | deviceCompleteResume _ =>
      exact hBase

/-- **Universal MMIO Multi-Step Trace Guest-RAM Spatial Confinement**. -/
theorem T_virtioDevice_mmio_trace_writes_confined_to_ram {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction)
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (a : Nat) (hOut : ¬ mmioCfg.ram.ContainsAddr a) :
    (runVirtioMmioTrace d cfg mmioCfg pol ds acts).1.mem a = ds.mem a := by
  have hFold : ∀ (xs : List MmioDeviceAction) (cur : MmioDeviceState St) (acc : List MmioDeviceStepResult),
      VirtioMmioInv d inv cfg mmioCfg cur → cur.mem a = ds.mem a →
      (xs.foldl (fun (c, l) act =>
        let (c', r) := stepVirtioMmio d cfg mmioCfg pol c act
        (c', l ++ [r])) (cur, acc)).1.mem a = ds.mem a := by
    intro xs
    induction xs with
    | nil => intro cur acc _ hEq; exact hEq
    | cons act rest ih =>
      intro cur acc hCur hEq
      have hStepMem := T_virtioDevice_mmio_step_writes_confined_to_ram cfg mmioCfg pol cur act hCur a hOut
      exact ih _ _ (stepVirtioMmio_preserves_inv hLaw cfg mmioCfg pol hCur act) (hStepMem.trans hEq)
  exact hFold acts ds [] hInv rfl

/-! ## 6. Universal Reset, Ring-Reset, Gating, Suspend, Zero-Config & Feature-Lock Consequences -/

/-- **Universal PCI Full Reset Soundness Theorem (§2.4, §2.5, §4.1)**:
    Writing `device_status = 0` on ANY lawful PCI device wipes all active queues, invokes `onReset`,
    restores `configSpace.bytes = d.initConfigBytes cfg pciCfg.configSpaceSize`, clears `featuresLocked`,
    leaves guest `ByteMem` untouched, and preserves `VirtioPciInv`. -/
theorem T_virtioDevice_pci_reset_sound {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat)
    (hInv : VirtioPciInv d inv cfg pciCfg ds) :
    let res := stepVirtioPci d cfg pciCfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 0))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.transport.featuresLocked = false ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.bridged.transport.configSpace.bytes = d.initConfigBytes cfg pciCfg.configSpaceSize ∧
    res.1.devState = (d.protocol cfg).onReset ds.devState ∧
    res.1.mem = ds.mem ∧
    VirtioPciInv d inv cfg pciCfg res.1 := by
  have hInv' := stepVirtioPci_preserves_inv hLaw cfg pciCfg pol hInv (.transport (.writeCommon PCI_COMMON_STATUS 1 0))
  have hT := (T_pci_reset_complete pciCfg ds.bridged.transport).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK) = false := by decide
  have hStep : stepPciDevice (d.protocol cfg) pciCfg pol ds (.transport (.writeCommon PCI_COMMON_STATUS 1 0)) =
      ({ bridged := { transport := resetPciState pciCfg ds.bridged.transport.configSpace, activeQueues := [] }
         mem := ds.mem
         devState := (d.protocol cfg).onReset ds.devState },
       .transportStep (.ok (resetPciState pciCfg ds.bridged.transport.configSpace)) none) := by
    unfold stepPciDevice stepPciBridged
    simp only [hT, hNe, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hInv'⟩
  all_goals (unfold stepVirtioPci; simp [hStep, resetPciState, initPciState, activeQueueInFlightCount, lookupActiveQueue])

/-- **Universal MMIO Full Reset Soundness Theorem (§2.4, §2.5, §4.2)**:
    Writing `Status = 0` on ANY lawful MMIO device wipes all active queues, invokes `onReset`,
    restores `configSpace.bytes = d.initConfigBytes cfg mmioCfg.configSpaceSize`, clears `featuresLocked`,
    leaves guest `ByteMem` untouched, and preserves `VirtioMmioInv`. -/
theorem T_virtioDevice_mmio_reset_sound {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat)
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds) :
    let res := stepVirtioMmio d cfg mmioCfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 0))
    res.1.bridged.transport.status = 0 ∧
    res.1.bridged.transport.featuresLocked = false ∧
    res.1.bridged.activeQueues = [] ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    res.1.bridged.transport.configSpace.bytes = d.initConfigBytes cfg mmioCfg.configSpaceSize ∧
    res.1.devState = (d.protocol cfg).onReset ds.devState ∧
    res.1.mem = ds.mem ∧
    VirtioMmioInv d inv cfg mmioCfg res.1 := by
  have hInv' := stepVirtioMmio_preserves_inv hLaw cfg mmioCfg pol hInv (.transport (.writeReg MMIO_REG_STATUS 4 0))
  have hProp := (VirtioDeviceSpec.mmioConfigValid_iff hLaw cfg mmioCfg).mp hInv.2.1
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    rw [hProp.profile_mmio_ok.device_id_match]; exact hProp.profile_mmio_ok.valid_device_id
  have hT := (T_mmio_reset_complete mmioCfg ds.bridged.transport hDevNe).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK) = false := by decide
  have hNotCfg : ¬ (MMIO_REG_STATUS ≥ MMIO_REG_CONFIG_BASE) := by decide
  have hStep : stepMmioDevice (d.protocol cfg) mmioCfg pol ds (.transport (.writeReg MMIO_REG_STATUS 4 0)) =
      ({ bridged := { transport := resetMmioState mmioCfg ds.bridged.transport.configSpace, activeQueues := [] }
         mem := ds.mem
         devState := (d.protocol cfg).onReset ds.devState },
       .transportStep (.ok (resetMmioState mmioCfg ds.bridged.transport.configSpace)) none) := by
    unfold stepMmioDevice stepMmioBridged
    simp only [hT, hNe, Nat.zero_mod, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hInv'⟩
  all_goals (unfold stepVirtioMmio; simp [hNotCfg, hStep, resetMmioState, initMmioState, activeQueueInFlightCount, lookupActiveQueue])

/-- **Universal PCI Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.1)**. -/
theorem T_virtioDevice_pci_ring_reset_isolates_siblings {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) {q : QueueSlotConfig}
    (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepVirtioPci d cfg pciCfg pol ds (.transport (.completeQueueReset qIdx))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = (d.protocol cfg).onQueueReset qIdx ds.devState ∧
    res.1.mem = ds.mem ∧
    VirtioPciInv d inv cfg pciCfg res.1 := by
  have hBase := T_pciDevice_ring_reset_wipes_inflight_and_isolates_siblings
    (d.protocol cfg) pciCfg pol ds qIdx hCanRst hq hRst
  have hInv' := stepVirtioPci_preserves_inv hLaw cfg pciCfg pol hInv (.transport (.completeQueueReset qIdx))
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2, hInv'⟩

/-- **Universal MMIO Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.2)**. -/
theorem T_virtioDevice_mmio_ring_reset_isolates_siblings {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) {q : QueueSlotConfig}
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let res := stepVirtioMmio d cfg mmioCfg pol ds (.transport (.completeQueueReset qIdx))
    lookupActiveQueue res.1.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount res.1.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue res.1.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    res.1.devState = (d.protocol cfg).onQueueReset qIdx ds.devState ∧
    res.1.mem = ds.mem ∧
    VirtioMmioInv d inv cfg mmioCfg res.1 := by
  have hBase := T_mmioDevice_ring_reset_wipes_inflight_and_isolates_siblings
    (d.protocol cfg) mmioCfg pol ds qIdx hCanRst hq hRst
  have hInv' := stepVirtioMmio_preserves_inv hLaw cfg mmioCfg pol hInv (.transport (.completeQueueReset qIdx))
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2, hInv'⟩

/-- **Universal PCI Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**:
    Whenever `isDeviceLive = false` and `isDeviceSuspendingDrain = false`, EVERY `DeviceQueueAction`
    on ANY device returns `.blockedNotOperational` without mutating state or guest `ByteMem`. -/
theorem T_virtioDevice_pci_pre_driver_ok_blocked {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepVirtioPci d cfg pciCfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational :=
  T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged (d.protocol cfg) pciCfg pol ds qAct hNotLive hNoDrain

/-- **Universal MMIO Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**. -/
theorem T_virtioDevice_mmio_pre_driver_ok_blocked {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let res := stepVirtioMmio d cfg mmioCfg pol ds (.queue qAct)
    res.1.bridged = ds.bridged ∧
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    res.2 = .queueStep .blockedNotOperational :=
  T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged (d.protocol cfg) mmioCfg pol ds qAct hNotLive hNoDrain

/-- **Universal PCI §3.4.1 Suspend Config-Write Prohibition Theorem**:
    For EVERY lawful VirtIO device, while `VIRTIO_STATUS_SUSPEND` is set, driver writes to
    device configuration space are ALWAYS rejected and leave `bridged`, `devState`, and `mem` untouched. -/
theorem T_virtioDevice_pci_config_write_suspended_rejected {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (offset width val : Nat)
    (hSusp : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true) :
    let res := stepVirtioPci d cfg pciCfg pol ds (.transport (.writeDeviceConfig offset width val))
    res.1 = ds ∧
    ∃ err, res.2 = .transportStep (.rejected err ds.bridged.transport) none := by
  have hCanF : canWriteConfigSpace ds.bridged.transport.status = false := by
    unfold canWriteConfigSpace; simp [hSusp]
  unfold stepVirtioPci; dsimp only
  cases hCW : d.onConfigWrite cfg pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
      ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState offset width val with
  | handled dev' newBytes? =>
    exact False.elim (hLaw.onConfigWrite_suspended_not_handled cfg pciCfg.offeredFeatures
      ds.bridged.transport.driverFeatures ds.bridged.transport.status
      ds.bridged.transport.configSpace ds.devState offset width val hSusp dev' newBytes? hCW)
  | rejectReadOnly => exact ⟨rfl, .readOnlyRegister offset, rfl⟩
  | rejectNotAllowed => exact ⟨rfl, .configAccessNotAllowed ds.bridged.transport.status, rfl⟩
  | rejectOutOfBounds => exact ⟨rfl, .configOutOfBounds offset width, rfl⟩
  | delegateTransport =>
    refine ⟨?_, .configAccessNotAllowed ds.bridged.transport.status, ?_⟩
    · unfold stepPciDevice stepPciBridged stepPci; simp [hCanF]
    · unfold stepPciDevice stepPciBridged stepPci; simp [hCanF]

/-- **Universal MMIO §3.4.1 Suspend Config-Write Prohibition Theorem**:
    For EVERY lawful VirtIO device, while `VIRTIO_STATUS_SUSPEND` is set, driver writes to
    MMIO device configuration space (`offset ≥ 0x100`) are ALWAYS rejected and leave state untouched. -/
theorem T_virtioDevice_mmio_config_write_suspended_rejected {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (offset width val : Nat)
    (hCfgOff : offset ≥ MMIO_REG_CONFIG_BASE)
    (hSusp : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true) :
    let res := stepVirtioMmio d cfg mmioCfg pol ds (.transport (.writeReg offset width val))
    res.1 = ds ∧
    ∃ err, res.2 = .transportStep (.rejected err ds.bridged.transport) none := by
  have hCanF : canWriteConfigSpace ds.bridged.transport.status = false := by
    unfold canWriteConfigSpace; simp [hSusp]
  unfold stepVirtioMmio; dsimp only
  simp only [hCfgOff, ↓reduceIte]
  by_cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
  · simp only [hPh, ↓reduceIte]; exact ⟨trivial, .placeholderDevice, rfl⟩
  · have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := Bool.eq_false_iff.mpr hPh
    have hNotSt : offset ≠ MMIO_REG_STATUS := by unfold MMIO_REG_STATUS MMIO_REG_CONFIG_BASE at *; omega
    simp only [hPhF, Bool.false_eq_true, ↓reduceIte]
    cases hCW : d.onConfigWrite cfg mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
        ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState
        (offset - MMIO_REG_CONFIG_BASE) width val with
    | handled dev' newBytes? =>
      exact False.elim (hLaw.onConfigWrite_suspended_not_handled cfg mmioCfg.offeredFeatures
        ds.bridged.transport.driverFeatures ds.bridged.transport.status
        ds.bridged.transport.configSpace ds.devState (offset - MMIO_REG_CONFIG_BASE) width val hSusp dev' newBytes? hCW)
    | rejectReadOnly => exact ⟨rfl, .writeToReadOnlyRegister offset, rfl⟩
    | rejectNotAllowed => exact ⟨rfl, .configAccessNotAllowed ds.bridged.transport.status, rfl⟩
    | rejectOutOfBounds => exact ⟨rfl, .configOutOfBounds offset width, rfl⟩
    | delegateTransport =>
      refine ⟨?_, .configAccessNotAllowed ds.bridged.transport.status, ?_⟩
      · unfold stepMmioDevice stepMmioBridged stepMmio stepMmioWrite; simp [hPhF, hCfgOff, hCanF, hNotSt]
      · unfold stepMmioDevice stepMmioBridged stepMmio stepMmioWrite; simp [hPhF, hCfgOff, hCanF, hNotSt]

/-- **Universal PCI Zero-Config-Space Invariance Theorem (§2.5, §4.1, §5)**:
    For ANY lawful device with `d.profile.hasConfigSpace = false`, EVERY `PciDeviceAction`
    keeps `configSpace = { bytes := [], generation := 0 }` and `pendingConfigSpace = none`,
    and rejects every `.deviceUpdateConfig`. -/
theorem T_virtioDevice_pci_zero_config_space_invariant {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St)
    (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (hNoCfg : d.profile.hasConfigSpace = false) :
    (∀ act,
      (stepVirtioPci d cfg pciCfg pol ds act).1.bridged.transport.configSpace =
        { bytes := [], generation := 0 } ∧
      (stepVirtioPci d cfg pciCfg pol ds act).1.bridged.transport.pendingConfigSpace = none) ∧
    (∀ offset newBytes,
      stepVirtioPci d cfg pciCfg pol ds (.transport (.deviceUpdateConfig offset newBytes)) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)) := by
  constructor
  · intro act
    exact (stepVirtioPci_preserves_inv hLaw cfg pciCfg pol hInv act).2.2.2.2.2.2.1 hNoCfg
  · intro offset newBytes
    have hProf : (d.protocol cfg).profile.hasConfigSpace = false := by
      rw [hLaw.protocol_profile_eq]; exact hNoCfg
    have hZ := T_pciDevice_zero_config_rejects_deviceUpdateConfig (d.protocol cfg) pciCfg pol ds offset newBytes (Or.inl hProf)
    exact Prod.ext hZ.1 hZ.2

/-- **Universal MMIO Zero-Config-Space Invariance Theorem (§2.5, §4.2, §5)**:
    For ANY lawful device with `d.profile.hasConfigSpace = false`, EVERY `MmioDeviceAction`
    keeps `configSpace = { bytes := [], generation := 0 }` and `pendingConfigSpace = none`,
    and rejects every `.deviceUpdateConfig`. -/
theorem T_virtioDevice_mmio_zero_config_space_invariant {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St)
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (hNoCfg : d.profile.hasConfigSpace = false) :
    (∀ act,
      (stepVirtioMmio d cfg mmioCfg pol ds act).1.bridged.transport.configSpace =
        { bytes := [], generation := 0 } ∧
      (stepVirtioMmio d cfg mmioCfg pol ds act).1.bridged.transport.pendingConfigSpace = none) ∧
    (∀ offset newBytes,
      stepVirtioMmio d cfg mmioCfg pol ds (.transport (.deviceUpdateConfig offset newBytes)) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)) := by
  constructor
  · intro act
    exact (stepVirtioMmio_preserves_inv hLaw cfg mmioCfg pol hInv act).2.2.2.2.2.2.1 hNoCfg
  · intro offset newBytes
    have hProf : (d.protocol cfg).profile.hasConfigSpace = false := by
      rw [hLaw.protocol_profile_eq]; exact hNoCfg
    have hZ := T_mmioDevice_zero_config_rejects_deviceUpdateConfig (d.protocol cfg) mmioCfg pol ds offset newBytes (Or.inl hProf)
    exact Prod.ext hZ.1 hZ.2

/-- **Universal PCI `FEATURES_OK` Lock, Hook & Queue-Narrowing Theorem (§2.2, §3.1.1, §4.1, §5)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER` (when `!featuresLocked` and
    profile/transport accept features) locks `featuresLocked = true`, invokes `onFeaturesLocked`,
    establishes `inv.FeaturesLockedInv`, applies `d.onFeaturesLockedQueues`, preserves `mem`,
    and preserves `VirtioPciInv`. -/
theorem T_virtioDevice_pci_features_ok_locks_and_narrows {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St)
    (hInv : VirtioPciInv d inv cfg pciCfg ds)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hUnlocked : ds.bridged.transport.featuresLocked = false)
    (hAcc : d.acceptedFeaturesValid .pci pciCfg.offeredFeatures
      ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true) :
    let res := stepVirtioPci d cfg pciCfg pol ds
      (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))
    res.1.bridged.transport.featuresLocked = true ∧
    res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
    res.1.bridged.transport.queues =
      d.onFeaturesLockedQueues cfg ds.bridged.transport.driverFeatures ds.bridged.transport.queues ∧
    res.1.devState = (d.protocol cfg).onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState ∧
    inv.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures res.1.devState ∧
    res.1.mem = ds.mem ∧
    VirtioPciInv d inv cfg pciCfg res.1 := by
  have hInv' := stepVirtioPci_preserves_inv hLaw cfg pciCfg pol hInv
    (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK))
  have hProp := (VirtioDeviceSpec.pciConfigValid_iff hLaw cfg pciCfg).mp hInv.2.1
  have hProfEq := hLaw.protocol_profile_eq cfg
  have hPO : (d.protocol cfg).profile.offeredFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap = true := by
    rw [hProfEq]; exact (DeviceProfile.offeredFeaturesValid_iff _ _ _ _ _).mpr hProp.profile_pci_ok.offered_features
  have hPA : (d.protocol cfg).profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures
      ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true := by
    rw [hProfEq]; exact hAcc
  have hTO : deviceOfferedFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap = true := by
    have hDep : DeviceOfferedFeaturesProp .pci pciCfg.offeredFeatures
        (d.profile.deviceFeatureDeps ++ pciCfg.featureDeps) pciCfg.sriovCap :=
      DeviceProfile.offeredFeaturesValid_implies_transport hProp.profile_pci_ok.offered_features
    exact (deviceOfferedFeaturesValid_iff .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap).mpr
      ⟨hDep.offers_version_1, hDep.transport_allowed,
       fun dep hMem => hDep.deps_satisfied dep (List.mem_append_right _ hMem)⟩
  have hTA : driverAcceptedFeaturesValid .pci pciCfg.offeredFeatures
      ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true := by
    have hAccP := (DeviceProfile.acceptedFeaturesValid_iff d.profile .pci pciCfg.offeredFeatures
      ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap).mp hAcc
    exact (driverAcceptedFeaturesValid_iff .pci pciCfg.offeredFeatures
      ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap).mpr
      ⟨hAccP.accepts_version_1, hAccP.subset_of_offered,
       nat_and_subset_trans hAccP.profile_allowed (d.profile.allowedFeaturesMask_subset_transport .pci pciCfg.sriovCap),
       fun dep hMem => hAccP.deps_satisfied dep (List.mem_append_right _ hMem)⟩
  have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK true
      (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) =
      .advanced STATUS_INIT_FEATURES_OK := by
    simp [hUnlocked]; decide
  have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
  let t1 : PciState := { ds.bridged.transport with
    status := STATUS_INIT_FEATURES_OK
    featuresLocked := true
    activated := ds.bridged.transport.activated
    suspendTransition := .none }
  let t2 : PciState := { t1 with
    queues := d.onFeaturesLockedQueues cfg ds.bridged.transport.driverFeatures ds.bridged.transport.queues }
  have hStepT : stepPci pciCfg ds.bridged.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK) =
      .ok t1 := by
    unfold stepPci stepPciWriteCommon
    simp only [PCI_COMMON_STATUS, hSt, hTO, hTA, Bool.and_self]
    rw [hVal]; simp [t1, hFok, hDok]
  have hNe0 : (STATUS_INIT_FEATURES_OK == 0) = false := by decide
  have hStepD : stepPciDevice (d.protocol cfg) pciCfg pol ds
      (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK)) =
      ({ bridged := { transport := t1, activeQueues := ds.bridged.activeQueues },
         mem := ds.mem,
         devState := (d.protocol cfg).onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState },
       .transportStep (.ok t1) none) := by
    unfold stepPciDevice stepPciBridged
    simp [hSt, hPO, hPA, hStepT, hNe0, t1]
  have hResEq : stepVirtioPci d cfg pciCfg pol ds
      (.transport (.writeCommon PCI_COMMON_STATUS 1 STATUS_INIT_FEATURES_OK)) =
      ({ bridged := { transport := t2, activeQueues := ds.bridged.activeQueues },
         mem := ds.mem,
         devState := (d.protocol cfg).onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState },
       .transportStep (.ok t2) none) := by
    unfold stepVirtioPci
    simp [hNe0, hSt, hUnlocked, hStepD, t1, t2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hInv'⟩
  · rw [hResEq]
  · rw [hResEq]
  · rw [hResEq]
  · rw [hResEq]
  · rw [hResEq]; exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).2
  · rw [hResEq]

/-- **Universal MMIO `FEATURES_OK` Lock, Hook & Queue-Narrowing Theorem (§2.2, §3.1.1, §4.2, §5)**. -/
theorem T_virtioDevice_mmio_features_ok_locks_and_narrows {Cfg St : Type}
    {d : VirtioDeviceSpec Cfg St} {inv : VirtioDeviceInvariants d}
    (hLaw : VirtioDeviceLawful d inv)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St)
    (hInv : VirtioMmioInv d inv cfg mmioCfg ds)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hUnlocked : ds.bridged.transport.featuresLocked = false)
    (hAcc : d.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
      ds.bridged.transport.driverFeatures mmioCfg.featureDeps false = true) :
    let res := stepVirtioMmio d cfg mmioCfg pol ds
      (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))
    res.1.bridged.transport.featuresLocked = true ∧
    res.1.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
    res.1.bridged.transport.queues =
      d.onFeaturesLockedQueues cfg ds.bridged.transport.driverFeatures ds.bridged.transport.queues ∧
    res.1.devState = (d.protocol cfg).onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState ∧
    inv.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures res.1.devState ∧
    res.1.mem = ds.mem ∧
    VirtioMmioInv d inv cfg mmioCfg res.1 := by
  have hInv' := stepVirtioMmio_preserves_inv hLaw cfg mmioCfg pol hInv
    (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK))
  have hProp := (VirtioDeviceSpec.mmioConfigValid_iff hLaw cfg mmioCfg).mp hInv.2.1
  have hProfEq := hLaw.protocol_profile_eq cfg
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    rw [hProp.profile_mmio_ok.device_id_match]; exact hProp.profile_mmio_ok.valid_device_id
  have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevNe
  have hPhNe : (mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDevNe
  have hPO : (d.protocol cfg).profile.offeredFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false = true := by
    rw [hProfEq]; exact (DeviceProfile.offeredFeaturesValid_iff _ _ _ _ _).mpr hProp.profile_mmio_ok.offered_features
  have hPA : (d.protocol cfg).profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
      ds.bridged.transport.driverFeatures mmioCfg.featureDeps false = true := by
    rw [hProfEq]; exact hAcc
  have hTO : deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps = true := by
    have hDep : DeviceOfferedFeaturesProp .mmio mmioCfg.offeredFeatures
        (d.profile.deviceFeatureDeps ++ mmioCfg.featureDeps) false :=
      DeviceProfile.offeredFeaturesValid_implies_transport hProp.profile_mmio_ok.offered_features
    exact (deviceOfferedFeaturesValid_iff .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false).mpr
      ⟨hDep.offers_version_1, hDep.transport_allowed,
       fun dep hMem => hDep.deps_satisfied dep (List.mem_append_right _ hMem)⟩
  have hTA : driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures
      ds.bridged.transport.driverFeatures mmioCfg.featureDeps = true := by
    have hAccP := (DeviceProfile.acceptedFeaturesValid_iff d.profile .mmio mmioCfg.offeredFeatures
      ds.bridged.transport.driverFeatures mmioCfg.featureDeps false).mp hAcc
    exact (driverAcceptedFeaturesValid_iff .mmio mmioCfg.offeredFeatures
      ds.bridged.transport.driverFeatures mmioCfg.featureDeps false).mpr
      ⟨hAccP.accepts_version_1, hAccP.subset_of_offered,
       nat_and_subset_trans hAccP.profile_allowed (d.profile.allowedFeaturesMask_subset_transport .mmio false),
       fun dep hMem => hAccP.deps_satisfied dep (List.mem_append_right _ hMem)⟩
  have hMod : STATUS_INIT_FEATURES_OK % U32_MOD = STATUS_INIT_FEATURES_OK := by decide
  have hNotCfg : ¬ (MMIO_REG_STATUS ≥ MMIO_REG_CONFIG_BASE) := by decide
  have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK true
      (ds.bridged.transport.featuresLocked && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_F_SUSPEND) =
      .advanced STATUS_INIT_FEATURES_OK := by
    simp [hUnlocked]; decide
  have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
  have hWOk : (4 != 4 || MMIO_REG_STATUS % 4 != 0) = false := by decide
  let t1 : MmioState := { ds.bridged.transport with
    status := STATUS_INIT_FEATURES_OK
    featuresLocked := true
    activated := ds.bridged.transport.activated
    suspendTransition := .none }
  let t2 : MmioState := { t1 with
    queues := d.onFeaturesLockedQueues cfg ds.bridged.transport.driverFeatures ds.bridged.transport.queues }
  have hStepT : stepMmio mmioCfg ds.bridged.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK) =
      .ok t1 := by
    unfold stepMmio stepMmioWrite
    simp only [hPhF, hNotCfg, hWOk, Bool.false_eq_true, ↓reduceIte]
    simp only [MMIO_REG_STATUS, hMod, hSt, hTO, hTA, Bool.and_self]
    rw [hVal]; simp [t1, hFok, hDok]
  have hNe0 : (STATUS_INIT_FEATURES_OK == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset MMIO_REG_STATUS = false := by decide
  have hNotReady : (MMIO_REG_STATUS == MMIO_REG_QUEUE_READY) = false := by decide
  have hNotNotify : (MMIO_REG_STATUS == MMIO_REG_QUEUE_NOTIFY) = false := by decide
  have hStepD : stepMmioDevice (d.protocol cfg) mmioCfg pol ds
      (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK)) =
      ({ bridged := { transport := t1, activeQueues := ds.bridged.activeQueues },
         mem := ds.mem,
         devState := (d.protocol cfg).onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState },
       .transportStep (.ok t1) none) := by
    unfold stepMmioDevice stepMmioBridged
    simp [hPhNe, hSt, hMod, hPO, hPA, hStepT, hNe0, hNotQ, hNotReady, hNotNotify, t1]
  have hResEq : stepVirtioMmio d cfg mmioCfg pol ds
      (.transport (.writeReg MMIO_REG_STATUS 4 STATUS_INIT_FEATURES_OK)) =
      ({ bridged := { transport := t2, activeQueues := ds.bridged.activeQueues },
         mem := ds.mem,
         devState := (d.protocol cfg).onFeaturesLocked ds.bridged.transport.driverFeatures ds.devState },
       .transportStep (.ok t2) none) := by
    unfold stepVirtioMmio
    simp [hNotCfg, hMod, hNe0, hSt, hUnlocked, hStepD, t1, t2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hInv'⟩
  · rw [hResEq]
  · rw [hResEq]
  · rw [hResEq]
  · rw [hResEq]
  · rw [hResEq]; exact (hLaw.onFeaturesLocked_sound cfg _ ds.devState hInv.1 hInv.2.2.2.1).2
  · rw [hResEq]

end LeanVirtio.Device
