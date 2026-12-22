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
# Unified VirtIO 1.4 Chapter 5 Device-Type Interface (§2.2, §2.4, §2.5, §2.6, §3.1, §4.1, §4.2, §5, §6)

Provides the shared device-type specification interface (`VirtioDeviceSpec Cfg St`) and generic
transport-bridged PCI / MMIO execution entrypoints shared across all OASIS VIRTIO 1.4 Chapter 5
device types (Entropy §5.4, Console §5.3, and future Block/Net/FS/Balloon/SCSI/GPU devices):
- `DeviceConfigWriteOutcome`: transport-agnostic outcome of device-specific driver writes to
  configuration space (delegating to standard transport writes, handling custom side effects such
  as §5.3.5.1 `emerg_wr`, or rejecting read-only / disallowed / out-of-bounds accesses)
- `VirtioDeviceSpec Cfg St`: complete Chapter 5 device-type bundle combining static `DeviceProfile`,
  device-specific config validation, device-to-transport compatibility, `DeviceProtocol St`,
  initial/post-reset config-space encoding, config-space write policy, and post-`FEATURES_OK`
  queue-table narrowing
- Independent declarative `VirtioDevicePciConfigProp` / `VirtioDeviceMmioConfigProp` specifications
- Generic `initVirtioPciState` / `stepVirtioPci` / `runVirtioPciTrace` and
  `initVirtioMmioState` / `stepVirtioMmio` / `runVirtioMmioTrace` runtimes

Paired with mandatory proof obligations (`VirtioDeviceContract` / `VirtioDeviceLawful`) and
universal derived safety theorems in `LeanVirtio.Proofs.Device.Interface`.
-/

module

public import LeanVirtio.Spec.Device.Runtime
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Transport-Agnostic Device Config-Space Write Outcome (§2.5, §5) -/

/-- Outcome of a device-specific driver write to device configuration space (§2.5, §4.1, §4.2, §5). -/
inductive DeviceConfigWriteOutcome (σ : Type) where
  /-- Delegate to standard Phase 2 transport write rules (`canWriteConfigSpace` + `writeLE?`). -/
  | delegateTransport
  /-- Device handled the write directly (e.g., §5.3.5.1 `emerg_wr` side effect or custom write),
      updating device state to `nextState` and optionally replacing configuration-space bytes. -/
  | handled (nextState : σ) (newConfigBytes : Option (List UInt8) := none)
  /-- Reject as a write to a read-only device configuration field (§2.5, §5). -/
  | rejectReadOnly
  /-- Reject because access is not permitted in the current status or feature state (§2.5, §3.4.1, §5). -/
  | rejectNotAllowed
  /-- Reject as out-of-bounds, invalid width, or misaligned access (§2.5, §4.1, §4.2). -/
  | rejectOutOfBounds
  deriving DecidableEq, Repr

/-! ## 2. Shared Chapter 5 Device-Type Specification Interface (`VirtioDeviceSpec`) -/

/-- Shared OASIS VIRTIO 1.4 Chapter 5 device-type specification interface parameterized by
    static device configuration `Cfg` and dynamic device state `St` (§2.2, §2.4, §2.5, §2.6, §3.1, §5).

    Every concrete VirtIO device type implements one `VirtioDeviceSpec Cfg St` value and proves
    the mandatory `VirtioDeviceLawful` contract in `LeanVirtio.Proofs.Device.Interface`. -/
structure VirtioDeviceSpec (Cfg St : Type) where
  /-- Static OASIS Chapter 5 profile (Device ID, queue count bounds, defined features, config space). -/
  profile                : DeviceProfile
  /-- Executable device-specific static configuration validity check (§5). -/
  configValid            : Cfg → Bool := fun _ => true
  /-- Executable compatibility check coupling `Cfg` with transport `(offeredFeatures, queueMaxSizes,
      configSpaceSize)` (§2.2, §2.5, §5). -/
  transportConfigCompat  : Cfg → (offeredFeatures : Nat) → (queueMaxSizes : List Nat) →
                           (configSpaceSize : Nat) → Bool := fun _ _ _ _ => true
  /-- Pure transport-independent Chapter 5 `DeviceProtocol` parameterized by `Cfg` (§2.7, §2.8, §5). -/
  protocol               : Cfg → DeviceProtocol St
  /-- Initial & post-reset device configuration space byte image for `(cfg, configSpaceSize)` (§2.4, §2.5). -/
  initConfigBytes        : Cfg → (configSpaceSize : Nat) → List UInt8 :=
    fun _ sz => List.replicate sz 0
  /-- Device-specific driver write policy for device configuration space (§2.5, §3.4.1, §5):
      receives `(cfg, offeredFeatures, driverFeatures, status, configSpace, devState, cfgOffset, width, val)`. -/
  onConfigWrite          : Cfg → (offeredFeatures : Nat) → (driverFeatures : Nat) →
                           (status : Nat) → ConfigSpaceState → St →
                           (cfgOffset width val : Nat) → DeviceConfigWriteOutcome St :=
    fun _ _ _ _ _ _ _ _ _ => .delegateTransport
  /-- Post-`FEATURES_OK` transport queue-slot narrowing hook (§2.2, §3.1.1, §5), e.g., marking
      optional feature-gated queues unavailable (`maxSize := 0`) when the driver omitted the feature. -/
  onFeaturesLockedQueues : Cfg → (driverFeatures : Nat) → List QueueSlotConfig → List QueueSlotConfig :=
    fun _ _ qs => qs

namespace VirtioDeviceSpec

/-- Executable check that `offered` complies with device `d`'s profile on transport `kind` (§2.2.2, §6.2). -/
def offeredFeaturesValid {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (kind : TransportKind) (offered : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) : Bool :=
  d.profile.offeredFeaturesValid kind offered extraDeps sriovCap

/-- Executable check that `accepted` complies with device `d`'s profile on transport `kind` (§2.2.1, §6.1). -/
def acceptedFeaturesValid {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (kind : TransportKind) (offered accepted : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) : Bool :=
  d.profile.acceptedFeaturesValid kind offered accepted extraDeps sriovCap

/-- Executable combined device + PCI transport configuration validity check (§2.2, §2.5, §4.1, §5). -/
def pciConfigValid {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (cfg : Cfg) (pciCfg : PciDeviceConfig) : Bool :=
  d.configValid cfg &&
  d.profile.pciConfigValid pciCfg &&
  d.transportConfigCompat cfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize

/-- Executable combined device + MMIO transport configuration validity check (§2.2, §2.5, §4.2, §5). -/
def mmioConfigValid {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (cfg : Cfg) (mmioCfg : MmioDeviceConfig) : Bool :=
  d.configValid cfg &&
  d.profile.mmioConfigValid mmioCfg &&
  d.transportConfigCompat cfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize

end VirtioDeviceSpec

/-! ## 3. Independent Declarative Combined Configuration Specifications (§4.1, §4.2, §5) -/

/-- Independent declarative specification of a valid device + PCI transport configuration pair
    for `d : VirtioDeviceSpec Cfg St` (§2.2, §2.5, §4.1, §5). -/
structure VirtioDevicePciConfigProp {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (ConfigValid : Cfg → Prop)
    (TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) : Prop where
  config_valid     : ConfigValid cfg
  profile_pci_ok   : DeviceProfilePciConfigProp d.profile pciCfg
  transport_compat : TransportConfigCompat cfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize

/-- Independent declarative specification of a valid device + MMIO transport configuration pair
    for `d : VirtioDeviceSpec Cfg St` (§2.2, §2.5, §4.2, §5). -/
structure VirtioDeviceMmioConfigProp {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (ConfigValid : Cfg → Prop)
    (TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) : Prop where
  config_valid     : ConfigValid cfg
  profile_mmio_ok  : DeviceProfileMmioConfigProp d.profile mmioCfg
  transport_compat : TransportConfigCompat cfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize

/-! ## 4. Generic Chain & Transport-Bridged PCI / MMIO Runtimes (§2.4, §2.5, §3.1, §4.1, §4.2, §5) -/

/-- Execute one accepted `(readable, writable)` chain on queue `qIdx` through `d`'s protocol (§2.7, §2.8, §5). -/
def execVirtioChain {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (cfg : Cfg) (st : St) (mem : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) : DeviceExecOutcome St :=
  execDeviceProtocolChain (d.protocol cfg) st mem qIdx readable writable

/-- Initial clean post-reset PCI state for any device implementing `d : VirtioDeviceSpec Cfg St`,
    populating `configSpace.bytes` via `d.initConfigBytes cfg pciCfg.configSpaceSize` (§2.4, §2.5, §4.1). -/
def initVirtioPciState {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (cfg : Cfg) (pciCfg : PciDeviceConfig)
    (mem : ByteMem := fun _ => 0) : PciDeviceState St :=
  let ds0 := initPciDeviceState (d.protocol cfg) pciCfg mem
  let cs' := { ds0.bridged.transport.configSpace with
    bytes := d.initConfigBytes cfg pciCfg.configSpaceSize }
  { ds0 with bridged := { ds0.bridged with transport := { ds0.bridged.transport with configSpace := cs' } } }

/-- Execute one unified `PciDeviceAction` on any Chapter 5 device implementing `d : VirtioDeviceSpec Cfg St`
    (§2.2, §2.4, §2.5, §2.6.1, §3.1.1, §4.1, §5):
    - Routes `.writeDeviceConfig` through `d.onConfigWrite` (supporting read-only fields, custom
      handlers such as §5.3.5.1 `emerg_wr`, or transport delegation).
    - Restores `d.initConfigBytes cfg pciCfg.configSpaceSize` upon `device_status = 0` reset (§2.4).
    - Applies `d.onFeaturesLockedQueues` upon successful `FEATURES_OK` feature lock (§3.1.1). -/
def stepVirtioPci {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (act : PciDeviceAction) :
    PciDeviceState St × PciDeviceStepResult :=
  match act with
  -- §2.5 / §4.1: kick payload is unused on device-config writes.
  | .transport (.writeDeviceConfig offset width val) _ =>
    match d.onConfigWrite cfg pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
        ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState offset width val with
    | .delegateTransport =>
      stepPciDevice (d.protocol cfg) pciCfg pol ds act
    | .handled dev' none =>
      ({ ds with devState := dev' }, .transportStep (.ok ds.bridged.transport) none)
    | .handled dev' (some newBytes) =>
      let cs' := { ds.bridged.transport.configSpace with bytes := newBytes }
      let t' := { ds.bridged.transport with configSpace := cs' }
      ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
        .transportStep (.ok t') none)
    | .rejectReadOnly =>
      (ds, .transportStep (.rejected (.readOnlyRegister offset) ds.bridged.transport) none)
    | .rejectNotAllowed =>
      (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
    | .rejectOutOfBounds =>
      (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
  | .transport (.writeCommon offset width val) memAvailIdx =>
    if offset == PCI_COMMON_STATUS && width == 1 && val == 0 then
      let (ds1, res) := stepPciDevice (d.protocol cfg) pciCfg pol ds
        (.transport (.writeCommon offset width val) memAvailIdx)
      match res with
      -- §2.4: successful reset restores initial device config-space bytes, ignoring prior snapshot and kick.
      | .transportStep (.ok _) _ =>
        let cs' := { ds1.bridged.transport.configSpace with
          bytes := d.initConfigBytes cfg pciCfg.configSpaceSize }
        let t' := { ds1.bridged.transport with configSpace := cs' }
        let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
        (ds2, .transportStep (.ok t') none)
      -- §2.4: non-ok status writes preserve `ds1` and `res` unchanged.
      | _ => (ds1, res)
    else if offset == PCI_COMMON_STATUS && width == 1 &&
        val == STATUS_INIT_FEATURES_OK &&
        ds.bridged.transport.status == STATUS_INIT_DRIVER &&
        !ds.bridged.transport.featuresLocked then
      let (ds1, res) := stepPciDevice (d.protocol cfg) pciCfg pol ds
        (.transport (.writeCommon offset width val) memAvailIdx)
      match res with
      -- §3.1.1: successful `FEATURES_OK` applies device queue-narrowing hook, ignoring prior snapshot.
      | .transportStep (.ok _) kOut =>
        let t' := { ds1.bridged.transport with
          queues := d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures ds1.bridged.transport.queues }
        let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
        (ds2, .transportStep (.ok t') kOut)
      -- §3.1.1: rejected `FEATURES_OK` preserves `ds1` and `res` unchanged.
      | _ => (ds1, res)
    else
      stepPciDevice (d.protocol cfg) pciCfg pol ds
        (.transport (.writeCommon offset width val) memAvailIdx)
  -- §4.1 / §5: all other transport and queue actions delegate directly to `stepPciDevice`.
  | _ =>
    stepPciDevice (d.protocol cfg) pciCfg pol ds act

/-- Execute a multi-step trace of `PciDeviceAction`s on any device implementing `d : VirtioDeviceSpec Cfg St`. -/
def runVirtioPciTrace {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction) :
    PciDeviceState St × List PciDeviceStepResult :=
  acts.foldl (fun (cur, acc) act =>
    let (cur', res) := stepVirtioPci d cfg pciCfg pol cur act
    (cur', acc ++ [res])) (ds, [])

/-- Initial clean post-reset MMIO state for any device implementing `d : VirtioDeviceSpec Cfg St`,
    populating `configSpace.bytes` via `d.initConfigBytes cfg mmioCfg.configSpaceSize` (§2.4, §2.5, §4.2). -/
def initVirtioMmioState {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St) (cfg : Cfg) (mmioCfg : MmioDeviceConfig)
    (mem : ByteMem := fun _ => 0) : MmioDeviceState St :=
  let ds0 := initMmioDeviceState (d.protocol cfg) mmioCfg mem
  let cs' := { ds0.bridged.transport.configSpace with
    bytes := d.initConfigBytes cfg mmioCfg.configSpaceSize }
  { ds0 with bridged := { ds0.bridged with transport := { ds0.bridged.transport with configSpace := cs' } } }

/-- Execute one unified `MmioDeviceAction` on any Chapter 5 device implementing `d : VirtioDeviceSpec Cfg St`
    (§2.2, §2.4, §2.5, §2.6.1, §3.1.1, §4.2, §5):
    - Routes `.writeReg` at `offset ≥ 0x100` through placeholder rejection and `d.onConfigWrite`.
    - Restores `d.initConfigBytes cfg mmioCfg.configSpaceSize` upon `Status = 0` reset (§2.4).
    - Applies `d.onFeaturesLockedQueues` upon successful `FEATURES_OK` feature lock (§3.1.1). -/
def stepVirtioMmio {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (act : MmioDeviceAction) :
    MmioDeviceState St × MmioDeviceStepResult :=
  match act with
  -- §4.2 / §2.5: kick payload is unused on MMIO config-space register writes.
  | .transport (.writeReg offset width val) _ =>
    if offset ≥ MMIO_REG_CONFIG_BASE then
      if mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
        (ds, .transportStep (.rejected .placeholderDevice ds.bridged.transport) none)
      else
        let cfgOff := offset - MMIO_REG_CONFIG_BASE
        match d.onConfigWrite cfg mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace ds.devState cfgOff width val with
        | .delegateTransport =>
          stepMmioDevice (d.protocol cfg) mmioCfg pol ds act
        | .handled dev' none =>
          ({ ds with devState := dev' }, .transportStep (.ok ds.bridged.transport) none)
        | .handled dev' (some newBytes) =>
          let cs' := { ds.bridged.transport.configSpace with bytes := newBytes }
          let t' := { ds.bridged.transport with configSpace := cs' }
          ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
            .transportStep (.ok t') none)
        | .rejectReadOnly =>
          (ds, .transportStep (.rejected (.writeToReadOnlyRegister offset) ds.bridged.transport) none)
        | .rejectNotAllowed =>
          (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
        | .rejectOutOfBounds =>
          (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
    else if offset == MMIO_REG_STATUS && width == 4 && val % U32_MOD == 0 then
      let (ds1, res) := stepMmioDevice (d.protocol cfg) mmioCfg pol ds act
      match res with
      -- §2.4: successful reset restores initial device config-space bytes, ignoring prior snapshot and kick.
      | .transportStep (.ok _) _ =>
        let cs' := { ds1.bridged.transport.configSpace with
          bytes := d.initConfigBytes cfg mmioCfg.configSpaceSize }
        let t' := { ds1.bridged.transport with configSpace := cs' }
        let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
        (ds2, .transportStep (.ok t') none)
      -- §2.4: non-ok status writes preserve `ds1` and `res` unchanged.
      | _ => (ds1, res)
    else if offset == MMIO_REG_STATUS && width == 4 &&
        val % U32_MOD == STATUS_INIT_FEATURES_OK &&
        ds.bridged.transport.status == STATUS_INIT_DRIVER &&
        !ds.bridged.transport.featuresLocked then
      let (ds1, res) := stepMmioDevice (d.protocol cfg) mmioCfg pol ds act
      match res with
      -- §3.1.1: successful `FEATURES_OK` applies device queue-narrowing hook, ignoring prior snapshot.
      | .transportStep (.ok _) kOut =>
        let t' := { ds1.bridged.transport with
          queues := d.onFeaturesLockedQueues cfg ds1.bridged.transport.driverFeatures ds1.bridged.transport.queues }
        let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
        (ds2, .transportStep (.ok t') kOut)
      -- §3.1.1: rejected `FEATURES_OK` preserves `ds1` and `res` unchanged.
      | _ => (ds1, res)
    else
      stepMmioDevice (d.protocol cfg) mmioCfg pol ds act
  -- §4.2 / §5: all non-`writeReg` actions delegate directly to `stepMmioDevice`.
  | _ =>
    stepMmioDevice (d.protocol cfg) mmioCfg pol ds act

/-- Execute a multi-step trace of `MmioDeviceAction`s on any device implementing `d : VirtioDeviceSpec Cfg St`. -/
def runVirtioMmioTrace {Cfg St : Type}
    (d : VirtioDeviceSpec Cfg St)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction) :
    MmioDeviceState St × List MmioDeviceStepResult :=
  acts.foldl (fun (cur, acc) act =>
    let (cur', res) := stepVirtioMmio d cfg mmioCfg pol cur act
    (cur', acc ++ [res])) (ds, [])

/-! ## OASIS Chapter 5 Shared Device Interface Traceability Bindings -/

attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] VirtioDeviceSpec
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepVirtioPci
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepVirtioMmio
attribute [oasis "console.conformance.driver_and_device_clauses" definition] VirtioDeviceSpec
attribute [oasis "console.conformance.driver_and_device_clauses" definition] stepVirtioPci
attribute [oasis "console.conformance.driver_and_device_clauses" definition] stepVirtioMmio

end LeanVirtio.Device
