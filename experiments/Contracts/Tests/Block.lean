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

public import Contracts.Proofs.Block
public import LeanVirtio.Proofs.Witnesses.Device.Entropy

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Block
open LeanVirtio LeanVirtio.Transport

/-! ## Boundary cases and negative tests -/

/-- A transfer starting at 2^64 − 1 cannot wrap around to sector zero. -/
theorem end_of_disk : fitsCheck 0xffffffffffffffff 0xffffffffffffffff 512 = false ∧
    fitsCheck 0xffffffffffffffff 0xfffffffffffffffe 512 = true ∧
    fitsCheck 10 8 1024 = true ∧ fitsCheck 10 9 1024 = false ∧
    fitsCheck 10 0 511 = false ∧ fitsCheck 10 0 513 = false := by decide

/-- Even a zero-byte read must reserve its status byte. -/
theorem read_status_slot : layoutCheck 1 0 (.read 0) = false ∧
    layoutCheck 1 1 (.read 0) = true ∧ layoutCheck 1 513 (.read 0) = true := by decide

/-- A missing status slot is different from an I/O error. -/
theorem no_status_fault (sectors : UInt64) (s : State) (r : ChainRequest)
    (hq : r.qIdx = 0) (zero : r.capacity = 0) :
    r.run (protocol sectors) s = .faulted s r.mem .zeroWritableCapacity := by
  unfold ChainRequest.capacity at zero
  simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, zero]

theorem oversized_fault (sectors : UInt64) (s : State) (r : ChainRequest)
    (hq : r.qIdx = 0) (large : U32_MOD ≤ r.capacity) :
    r.run (protocol sectors) s = .faulted s r.mem (.responseLengthOverflow32 r.capacity) := by
  have hn : r.capacity ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < U32_MOD) large)
  unfold ChainRequest.capacity at hn large ⊢
  simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hn, large]

/-- A valid status buffer can report a truncated header, a forbidden sector
on FLUSH, or an unsupported request, without changing the disk. -/
theorem rejection_examples :
    handle 2 initial 0 [1] true true 1 = .complete initial [1] ∧
    handle 2 Example.start 0 (encodeHeader 4 1) true true 1 = .complete Example.start [1] ∧
    handle 2 initial 0 (encodeHeader 4 0) true true 1 = .complete initial [2] ∧
    handle 2 initial 0 (encodeHeader 1 0 ++ [42]) true true 1 = .complete initial [1] ∧
    handle 2 initial 0 (encodeHeader 99 0) true true 1 = .complete initial [2] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Failed read data is unconstrained. A driver must inspect the last
byte even when an alternative device fills the failed region with nonzero data. -/
theorem alternative_failure (s : State) (h : s.online = false) (data : List UInt8)
    (len : data.length = 512) (different : data ≠ List.replicate 512 0) :
    let r := request 0 0 [] 513
    let bs := data ++ [1]
    Response 1 s r bs 513 ∧ Accept r bs 513 ∧
    bs ≠ failure 513 1 ∧ ¬ Effect .read s s 513 bs := by
  intro r bs
  have hp : parse r.input = .read 0 := by
    unfold r
    rw [request_input, parse, decode_encode]; rfl
  have hr : Response 1 s r bs 513 := by
    refine ⟨⟨rfl, Nat.zero_lt_succ 512, show 513 < U32_MOD by decide⟩, rfl, ?_, ?_⟩
    · simp [bs, len]
    · rw [hp]
      exact Or.inr (Or.inl ⟨trivial, Or.inr h, by simp [bs]⟩)
  refine ⟨hr, compatible _ _ _ _ _ (request_nodup ..) hr, ?_, ?_⟩
  · intro eq
    exact different (List.append_cancel_right eq)
  · simp [Effect, bs]

open Witnesses

namespace Walk

def sectors : UInt64 := 2

def mmio : MmioDeviceConfig :=
  { deviceId := 2
    offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit 9
    queueMaxSizes := [8]
    ram := witnessRam
    configSpaceSize := 8 }

/-- All requests and their data are resident before the first transport action.
The first and last payload bytes differ, and all response slots start at 0xEE. -/
def mem : ByteMem := fun a =>
  if 0x100040000 ≤ a && a < 0x100040010 then (encodeHeader 1 1).getD (a - 0x100040000) 0
  else if 0x100041000 ≤ a && a < 0x100041010 then (encodeHeader 4 0).getD (a - 0x100041000) 0
  else if 0x100042000 ≤ a && a < 0x100042010 then (encodeHeader 0 1).getD (a - 0x100042000) 0
  else if 0x100043000 ≤ a && a < 0x100043010 then (encodeHeader 255 0).getD (a - 0x100043000) 0
  else if 0x100044000 ≤ a && a < 0x100044010 then (encodeHeader 1 2).getD (a - 0x100044000) 0
  else if 0x100045000 ≤ a && a < 0x100045010 then (encodeHeader 8 0).getD (a - 0x100045000) 0
  else if a == 0x100050000 then 0x41
  else if a == 0x1000501FF then 0x42
  else if 0x100050000 < a && a < 0x1000501FF then 0x37
  else 0xEE

def serve (s : MmioDeviceState State) (avail : UInt16) (ds : List (Nat × SplitDesc)) :=
  stepMmioDevice (protocol sectors) mmio witnessPol s (.queue (.serveSplit 0 avail 0 ds [] 0 0))

def served (r : MmioDeviceStepResult) (n : Nat) : Bool :=
  match r with
  | .queueStep (.servedSplit e k _) => e.id == 0 && e.len.toNat == n && k == n
  | _ => false

def readsWord (s : MmioDeviceState State) (offset expected : Nat) : Bool :=
  match stepMmioRead mmio s.bridged.transport (MMIO_REG_CONFIG_BASE + offset) 4 with
  | .readOk v _ => v == expected
  | _ => false

/-- Exercise the generic MMIO bridge from reset. The device installs the
capacity through the configuration update action, then the driver negotiates
FLUSH and enables queue 0. All six chains reuse head 0 after completion.
A one-sector write at the last valid sector is followed by an unknown opcode,
a flush, a scatter-gather read with separate status, a past-end write and
GET_ID. Sampled bytes test placement, including sentinel bytes beyond the
descriptors. Both errors leave the queue operational. -/
def roundtrip : Bool :=
  let init := initMmioDeviceState (protocol sectors) mmio mem
  let (s0, _) := runMmioDeviceTrace (protocol sectors) mmio witnessPol init
    (.transport (.deviceUpdateConfig 0 (encodeU64LE sectors.toNat)) :: mmioInitActs (featureBit 9) 1)
  let (s1, wr) := serve s0 1 [
    (0, ⟨0x100040000, 16, VIRTQ_DESC_F_NEXT, 1⟩),
    (1, ⟨0x100050000, 512, VIRTQ_DESC_F_NEXT, 2⟩),
    (2, ⟨0x100060000, 1, VIRTQ_DESC_F_WRITE, 0⟩)]
  let (s2, err) := serve s1 2 [
    (0, ⟨0x100043000, 16, VIRTQ_DESC_F_NEXT, 1⟩),
    (1, ⟨0x100060001, 1, VIRTQ_DESC_F_WRITE, 0⟩)]
  let (s3, fl) := serve s2 3 [
    (0, ⟨0x100041000, 16, VIRTQ_DESC_F_NEXT, 1⟩),
    (1, ⟨0x100060002, 1, VIRTQ_DESC_F_WRITE, 0⟩)]
  let (s4, rd) := serve s3 4 [
    (0, ⟨0x100042000, 16, VIRTQ_DESC_F_NEXT, 1⟩),
    (1, ⟨0x100070000, 512, VIRTQ_DESC_F_NEXT ||| VIRTQ_DESC_F_WRITE, 2⟩),
    (2, ⟨0x100060003, 1, VIRTQ_DESC_F_WRITE, 0⟩)]
  let (s5, bad) := serve s4 5 [
    (0, ⟨0x100044000, 16, VIRTQ_DESC_F_NEXT, 1⟩),
    (1, ⟨0x100050000, 512, VIRTQ_DESC_F_NEXT, 2⟩),
    (2, ⟨0x100060004, 1, VIRTQ_DESC_F_WRITE, 0⟩)]
  let (s6, ident) := serve s5 6 [
    (0, ⟨0x100045000, 16, VIRTQ_DESC_F_NEXT, 1⟩),
    (1, ⟨0x100080000, 21, VIRTQ_DESC_F_WRITE, 0⟩)]
  (protocol sectors).profile.mmioConfigValid mmio &&
    readsWord s0 0 2 && readsWord s0 4 0 && s0.devState.flush &&
    served wr 1 && s1.mem 0x100060000 == 0 &&
    s1.devState.live 512 == 0x41 && s1.devState.stable 512 == 0 &&
    served err 1 && s2.mem 0x100060001 == 2 && s2.devState.stable 512 == 0 &&
    served fl 1 && s3.mem 0x100060002 == 0 &&
    s3.devState.stable 511 == 0 && s3.devState.stable 512 == 0x41 &&
    s3.devState.stable 1023 == 0x42 &&
    served rd 513 && s4.mem 0x100060003 == 0 &&
    s4.mem 0x100070000 == 0x41 && s4.mem 0x100070001 == 0x37 &&
    s4.mem 0x1000701FF == 0x42 && s4.mem 0x100070200 == 0xEE &&
    s4.mem 0x100060004 == 0xEE &&
    served bad 1 && s5.mem 0x100060004 == 1 && s5.devState.live 1024 == 0 &&
    served ident 21 && readByteStream s6.mem [⟨0x100080000, 20⟩] == serial &&
    s6.mem 0x100080014 == 0 && s6.mem 0x100080015 == 0xEE &&
    isDeviceLive s6.bridged.transport.status

end Walk

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem block_mmio_roundtrip : Walk.roundtrip = true := by decide +kernel

end LeanVirtio.Device.Block
end
