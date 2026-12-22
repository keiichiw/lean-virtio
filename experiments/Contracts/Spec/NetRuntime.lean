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

public import Contracts.Spec.Net
public import Contracts.Spec.Guarded

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Net
open LeanVirtio LeanVirtio.Transport

/-- The same host event can interleave with both transport interfaces. -/
inductive Event (A : Type) where
  | arrive (p : Frame)
  | device (act : A)

inductive Notice (B : Type) where
  | ingress (accepted : Bool)
  | device (out : B)
  deriving BEq

/-- A host event records whether ingress accepted the frame. A blocked
queue returns none and preserves the entire bridged state. -/
def mixedStep {S A B : Type} (inject : S → Frame → S)
    (device : S → A → S × Option B) (ds : S) : Event A → S × Option (Notice B)
  | .arrive p => (inject ds p, some (.ingress (frameCheck p)))
  | .device act =>
    let out := device ds act
    (out.1, out.2.map .device)

def stepMmio (cfg : MmioDeviceConfig) (pol : QueuePolicy) :=
  mixedStep (fun ds p => { ds with devState := arrive ds.devState p })
    (model.stepMmio cfg pol)

def stepPci (cfg : PciDeviceConfig) (pol : QueuePolicy) :=
  mixedStep (fun ds p => { ds with devState := arrive ds.devState p })
    (model.stepPci cfg pol)

end LeanVirtio.Device.Net
end
