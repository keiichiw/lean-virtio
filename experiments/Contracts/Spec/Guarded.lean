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
public import LeanVirtio.Spec.Device.Runtime

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-- Pops, completions and atomic service need a resource on the target
queue. Notification checks for earlier completions remain independent. -/
def DeviceQueueAction.serviceQueue : DeviceQueueAction → Option Nat
  | .popSplit q .. | .completeSplit q .. | .serveSplit q ..
  | .popPacked q .. | .completePacked q .. | .servePacked q .. => some q
  | .checkSplitNotify .. | .checkPackedNotify .. => none

namespace DeviceModel
variable {σ : Type}

def queueEnabled (M : DeviceModel σ) (s : σ) (a : DeviceQueueAction) : Bool :=
  match a.serviceQueue with
  | some q => M.canStart s q
  | none => true

/-- The guard precedes the transport step, so a deferred service cannot
consume a descriptor, signal an interrupt or change guest memory. -/
def mmioEnabled (M : DeviceModel σ) (s : σ) : MmioDeviceAction → Bool
  | .queue a => M.queueEnabled s a
  | .transport .. => true

def stepMmio (M : DeviceModel σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction) :
    MmioDeviceState σ × Option MmioDeviceStepResult :=
  if M.mmioEnabled ds.devState act then
    let out := stepMmioDevice M.protocol cfg pol ds act
    (out.1, some out.2)
  else (ds, none)

def pciEnabled (M : DeviceModel σ) (s : σ) : PciDeviceAction → Bool
  | .queue a => M.queueEnabled s a
  | .transport .. => true

def stepPci (M : DeviceModel σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction) :
    PciDeviceState σ × Option PciDeviceStepResult :=
  if M.pciEnabled ds.devState act then
    let out := stepPciDevice M.protocol cfg pol ds act
    (out.1, some out.2)
  else (ds, none)

end DeviceModel
end LeanVirtio.Device
end
