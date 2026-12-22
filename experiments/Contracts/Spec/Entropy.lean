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
public import LeanVirtio.Spec.Device.Entropy.Protocol

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-! ## Entropy -/

inductive EntropyOp where
  | fill

/-- Bookkeeping for the reference device. Each completed request adds at
least one byte under the strict policy. These counters are not wire fields. -/
def entropyInv (s : EntropyState) : Prop :=
  s.cursor = s.totalBytesServed ∧ s.requestsServed ≤ s.totalBytesServed

def entropyReady (cfg : EntropyConfig) : Prop :=
  cfg.pool ≠ [] ∧ cfg.maxChunk ≠ some 0

/-- The strict interpretation treats even a zero-length readable descriptor
as present. Positive capacity is the explicit AMB-ENT-02 assumption. -/
def entropyValid (r : ChainRequest) : Prop :=
  r.qIdx = ENTROPY_REQUESTQ ∧ EntropyDriverRequestValid .oasisStrict r.readable r.writable

/-- Fault priority is part of our strict policy, not an OASIS obligation. -/
def entropyFault (cfg : EntropyConfig) (r : ChainRequest) : DeviceFaultReason → Prop
  | .unexpectedQueue q => q = r.qIdx ∧ r.qIdx ≠ ENTROPY_REQUESTQ
  | .forbiddenReadableBuffers k =>
      r.qIdx = ENTROPY_REQUESTQ ∧ r.readable ≠ [] ∧ k = (readByteStream r.mem r.readable).length
  | .zeroWritableCapacity =>
      r.qIdx = ENTROPY_REQUESTQ ∧ r.readable = [] ∧ totalRangeBytes r.writable = 0
  | .emptyEntropySource => entropyValid r ∧ ¬ entropyReady cfg
  | _ => False

/-- The driver reads from the scatter/gather memory image, not from bs directly. -/
def entropyAccepts (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  let view := readByteStream (writeConsumerStream r.mem r.writable bs) r.writable
  let received := entropyDriverConsumeBytes view n
  received = bs ∧ EntropyDriverConsumeValid view n received

def entropyContract (cfg : EntropyConfig) : DeviceContract EntropyState where
  profile := entropyProfile
  Op := EntropyOp
  IsOp := fun .fill r => r.qIdx = ENTROPY_REQUESTQ
  Effect := fun .fill _ _ n _ => 0 < n
  Inv := entropyInv
  DriverValid := fun _ r => entropyValid r
  Ready := fun _ _ => entropyReady cfg
  ResponseValid := fun _ r bs n => EntropyDeviceResponseValid r.writable bs n
  Next := fun s r _ n s' =>
    entropyValid r ∧ entropyReady cfg ∧
    s'.cursor = s.cursor + n ∧ s'.totalBytesServed = s.totalBytesServed + n ∧
    s'.requestsServed = s.requestsServed + 1
  FaultAllowed := fun s r reason s' => s' = s ∧ entropyFault cfg r reason
  DriverAccept := entropyAccepts
  ResetPost := fun _ s' => s'.cursor = 0 ∧ s'.totalBytesServed = 0 ∧ s'.requestsServed = 0
  QueueResetPost := fun _ s s' => s' = s
  FeaturesPost := fun _ s s' => s' = s

def entropyModel (cfg : EntropyConfig) : DeviceModel EntropyState where
  protocol := entropyProtocol cfg
  checkRequest := fun _ r =>
    (r.qIdx == ENTROPY_REQUESTQ) && entropyDriverRequestCheck cfg.policy r.readable r.writable
  checkResponse := fun _ r bs n => entropyDeviceResponseCheck r.writable bs.length n

end LeanVirtio.Device

end
