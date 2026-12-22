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

public import Contracts.Spec.NetRuntime
public import Contracts.Proofs.Net
public import Contracts.Proofs.Guarded

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Net
open LeanVirtio LeanVirtio.Transport

private theorem blocked (s : State) (h : s.rx = []) : model.canStart s 0 = false := by
  change canStart s 0 = false
  simp [canStart, h]

theorem net_mmio_wait (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState State) (a : DeviceQueueAction)
    (empty : ds.devState.rx = []) (rx : a.serviceQueue = some 0) :
    stepMmio cfg pol ds (.device (.queue a)) = (ds, none) := by
  simp [stepMmio, mixedStep, model.stepMmio_wait cfg pol ds a 0 rx (blocked _ empty)]

theorem net_mmio_certified (cfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hc : DeviceProfileMmioConfigProp profile cfg) :
    RuntimeLaws contract model (stepMmio cfg pol) MmioDeviceState.devState
      (MmioDeviceInv protocol cfg) (initMmioDeviceState protocol cfg mem) where
  device := net_certified
  init := initMmioDeviceState_inv _ _ _ ((DeviceProfile.mmioConfigValid_iff _ _).mpr hc)
  project_init := rfl
  closed := by
    intro ds e h
    cases e with
    | arrive => exact h
    | device a => exact model.stepMmio_inv cfg pol ds a h
  project_step := by
    intro ds e h
    cases e with
    | arrive p => exact h.host ⟨p, rfl⟩
    | device a => exact model.stepMmio_reachable cfg pol ds a h

theorem net_mmio_trace (cfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (events : List (Event MmioDeviceAction)) (hc : DeviceProfileMmioConfigProp profile cfg) :
    let ds := (runDeviceActions (stepMmio cfg pol) (initMmioDeviceState protocol cfg mem) events).1
    MmioDeviceInv protocol cfg ds ∧ Inv ds.devState := by
  have h := (net_mmio_certified cfg pol mem hc).trace events
  exact ⟨h.1, h.2.2⟩

theorem net_pci_wait (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState State) (a : DeviceQueueAction)
    (empty : ds.devState.rx = []) (rx : a.serviceQueue = some 0) :
    stepPci cfg pol ds (.device (.queue a)) = (ds, none) := by
  simp [stepPci, mixedStep, model.stepPci_wait cfg pol ds a 0 rx (blocked _ empty)]

theorem net_pci_certified (cfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hc : DeviceProfilePciConfigProp profile cfg) :
    RuntimeLaws contract model (stepPci cfg pol) PciDeviceState.devState
      (PciDeviceInv protocol cfg) (initPciDeviceState protocol cfg mem) where
  device := net_certified
  init := initPciDeviceState_inv _ _ _ ((DeviceProfile.pciConfigValid_iff _ _).mpr hc)
  project_init := rfl
  closed := by
    intro ds e h
    cases e with
    | arrive => exact h
    | device a => exact model.stepPci_inv cfg pol ds a h
  project_step := by
    intro ds e h
    cases e with
    | arrive p => exact h.host ⟨p, rfl⟩
    | device a => exact model.stepPci_reachable cfg pol ds a h

theorem net_pci_trace (cfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (events : List (Event PciDeviceAction)) (hc : DeviceProfilePciConfigProp profile cfg) :
    let ds := (runDeviceActions (stepPci cfg pol) (initPciDeviceState protocol cfg mem) events).1
    PciDeviceInv protocol cfg ds ∧ Inv ds.devState := by
  have h := (net_pci_certified cfg pol mem hc).trace events
  exact ⟨h.1, h.2.2⟩

end LeanVirtio.Device.Net
end
