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

public import Contracts.Spec.Guarded
public import Contracts.Proofs.Framework

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

namespace DeviceModel
variable {σ : Type}

theorem stepMmio_run (M : DeviceModel σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction)
    (h : M.mmioEnabled ds.devState act = true) :
    let out := stepMmioDevice M.protocol cfg pol ds act
    M.stepMmio cfg pol ds act = (out.1, some out.2) := by
  simp only [stepMmio, h, ↓reduceIte]

theorem stepMmio_wait (M : DeviceModel σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (a : DeviceQueueAction) (q : Nat)
    (hq : a.serviceQueue = some q) (hblocked : M.canStart ds.devState q = false) :
    M.stepMmio cfg pol ds (.queue a) = (ds, none) := by
  simp [stepMmio, mmioEnabled, queueEnabled, hq, hblocked]

theorem stepMmio_reachable (M : DeviceModel σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (M.stepMmio cfg pol ds act).1.devState := by
  unfold stepMmio
  split
  · exact ProtocolReachable.mmioStep cfg pol ds act h
  · exact h

theorem stepMmio_inv (M : DeviceModel σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction) (h : MmioDeviceInv M.protocol cfg ds) :
    MmioDeviceInv M.protocol cfg (M.stepMmio cfg pol ds act).1 := by
  unfold stepMmio
  split
  · exact stepMmioDevice_preserves_inv M.protocol cfg pol h act
  · exact h

theorem stepPci_run (M : DeviceModel σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction)
    (h : M.pciEnabled ds.devState act = true) :
    let out := stepPciDevice M.protocol cfg pol ds act
    M.stepPci cfg pol ds act = (out.1, some out.2) := by
  simp only [stepPci, h, ↓reduceIte]

theorem stepPci_wait (M : DeviceModel σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (a : DeviceQueueAction) (q : Nat)
    (hq : a.serviceQueue = some q) (hblocked : M.canStart ds.devState q = false) :
    M.stepPci cfg pol ds (.queue a) = (ds, none) := by
  simp [stepPci, pciEnabled, queueEnabled, hq, hblocked]

theorem stepPci_reachable (M : DeviceModel σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction) (h : ProtocolReachable M ds.devState) :
    ProtocolReachable M (M.stepPci cfg pol ds act).1.devState := by
  unfold stepPci
  split
  · exact ProtocolReachable.pciStep cfg pol ds act h
  · exact h

theorem stepPci_inv (M : DeviceModel σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction) (h : PciDeviceInv M.protocol cfg ds) :
    PciDeviceInv M.protocol cfg (M.stepPci cfg pol ds act).1 := by
  unfold stepPci
  split
  · exact stepPciDevice_preserves_inv M.protocol cfg pol h act
  · exact h

end DeviceModel
end LeanVirtio.Device
end
