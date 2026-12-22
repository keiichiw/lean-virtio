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

public import Contracts.Spec.Block
public import Contracts.Proofs.Framework
public import LeanVirtio.Proofs.Basic

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Block
open LeanVirtio LeanVirtio.Transport

@[simp] theorem encodeHeader_length (kind : UInt32) (sector : UInt64) :
    (encodeHeader kind sector).length = 16 := rfl

@[simp] theorem decode_encode (kind : UInt32) (sector : UInt64) (body : List UInt8) :
    decodeHeader (encodeHeader kind sector ++ body) = some (kind, sector, body) := by
  have hk := Strong.decodeU32LE_encodeU32LE kind.toNat kind.toNat_lt
  have hs := Strong.decodeU64LE_encodeU64LE sector.toNat sector.toNat_lt
  unfold encodeHeader decodeHeader
  unfold LeanVirtio.encodeU64LE LeanVirtio.encodeU32LE at hk hs ⊢
  simp only [List.cons_append, List.nil_append] at hk hs ⊢
  rw [hk, hs, UInt32.ofNat_toNat, UInt64.ofNat_toNat]

@[simp] theorem decode_encode_empty (kind : UInt32) (sector : UInt64) :
    decodeHeader (encodeHeader kind sector) = some (kind, sector, []) := by
  simpa using decode_encode kind sector []

theorem decodeHeader_none_iff (bs : List UInt8) :
    decodeHeader bs = none ↔ bs.length < 16 := by
  fun_cases decodeHeader bs
  · simp
  · rename_i h
    simp only [true_iff]
    iterate 16
      cases bs
      · simp
      rename_i _ bs
    exact (h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl).elim

theorem decodeHeader_body {bs body : List UInt8} {kind : UInt32} {sector : UInt64}
    (h : decodeHeader bs = some (kind, sector, body)) :
    body = bs.drop 16 ∧ bs.length = 16 + body.length := by
  fun_cases decodeHeader bs <;> simp [decodeHeader] at h
  rcases h with ⟨_, _, rfl⟩
  exact ⟨rfl, Nat.add_comm _ 16⟩

-- Byte order and a nonzero ignored word are checked independently of the encoder.
example : decodeHeader [4, 3, 2, 1, 9, 9, 9, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0xaa] =
    some (0x01020304, 0x0102030405060708, [0xaa]) := by decide

@[simp] theorem readBytes_length (d : Disk) (offset n : Nat) :
    (readBytes d offset n).length = n := by
  simp [readBytes]

theorem readBytes_getElem (d : Disk) (offset n i : Nat) (h : i < n) :
    (readBytes d offset n)[i]'(by simpa using h) = d (offset + i) := by
  simp [readBytes]

theorem writeBytes_inside (d : Disk) (offset : Nat) (bs : List UInt8) (i : Nat)
    (h : i < bs.length) : writeBytes d offset bs (offset + i) = bs[i] := by
  simp [writeBytes, show ¬offset + i < offset by omega, List.getElem?_eq_getElem h]

theorem writeBytes_frame (d : Disk) (offset : Nat) (bs : List UInt8) (a : Nat)
    (h : a < offset ∨ offset + bs.length ≤ a) : writeBytes d offset bs a = d a := by
  by_cases hl : a < offset
  · simp [writeBytes, hl]
  · have hi : bs.length ≤ a - offset := by omega
    simp [writeBytes, hl, List.getElem?_eq_none hi]

theorem readBytes_writeBytes (d : Disk) (offset : Nat) (bs : List UInt8) :
    readBytes (writeBytes d offset bs) offset bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    rw [readBytes_getElem _ _ _ i hi, writeBytes_inside _ _ _ i hi]

theorem readBytes_writeBytes_disjoint (d : Disk) (offset : Nat) (bs : List UInt8)
    (start n : Nat) (h : start + n ≤ offset ∨ offset + bs.length ≤ start) :
    readBytes (writeBytes d offset bs) start n = readBytes d start n := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have hin : i < n := by simpa using hi
    rw [readBytes_getElem _ _ _ i hin, readBytes_getElem d _ _ i hin]
    exact writeBytes_frame _ _ _ _ (by omega)

/-- Adjacent, disjoint input and output ranges on queue zero. -/
def request (kind : UInt32) (a : UInt64) (body : List UInt8) (cap : Nat) : ChainRequest :=
  let bytes := encodeHeader kind a ++ body
  { mem := fun i => bytes[i]?.getD 0
    qIdx := 0
    readable := [⟨0, bytes.length⟩]
    writable := [⟨bytes.length, cap⟩] }

@[simp] theorem request_input (kind : UInt32) (a : UInt64) (body : List UInt8) (cap : Nat) :
    (request kind a body cap).input = encodeHeader kind a ++ body := by
  apply List.ext_getElem
  · simp [ChainRequest.input, readByteStream, request]
  · intro i _ hi
    simp only [ChainRequest.input, request, readByteStream, flatRanges_cons, flatRanges_nil,
      List.append_nil, GuestRange.flat, List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getElem?_eq_getElem hi, Option.getD_some]

@[simp] theorem request_capacity (kind : UInt32) (a : UInt64) (body : List UInt8) (cap : Nat) :
    (request kind a body cap).capacity = cap := rfl

theorem request_nodup (kind : UInt32) (a : UInt64) (body : List UInt8) (cap : Nat) :
    (flatRanges (request kind a body cap).writable).Nodup := by
  apply Strong.flatRanges_nodup_of_pairwise_disjoint
  simp [request]

theorem fits_iff (sectors a : UInt64) (n : Nat) :
    fitsCheck sectors a n = true ↔ Fits sectors a n := by
  simp only [fitsCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Fits]
  omega

theorem fits_bytes {sectors a : UInt64} {n : Nat} (h : Fits sectors a n) :
    a.toNat * 512 + n ≤ sectors.toNat * 512 := by
  unfold Fits at h
  omega

theorem layout_iff (sectors : UInt64) (cap : Nat) (c : Cmd) :
    layoutCheck sectors cap c = true ↔ Layout sectors cap c := by
  cases c <;> simp [layoutCheck, Layout, fits_iff]

theorem supports_iff (s : State) (c : Cmd) : supportsCheck s c = true ↔ Supports s c := by
  cases c <;> simp [supportsCheck, Supports]

theorem channel_iff (r : ChainRequest) : channelCheck r = true ↔ Channel r := by
  simp [channelCheck, Channel, and_assoc, Nat.pos_iff_ne_zero]

theorem request_iff (sectors : UInt64) (s : State) (r : ChainRequest) :
    checkRequest sectors s r = true ↔ Valid sectors s r := by
  simp [checkRequest, Valid, channel_iff, layout_iff, supports_iff, and_assoc]

theorem payload_iff (s : State) (cap : Nat) (bs : List UInt8) (c : Cmd) :
    payloadCheck s cap bs c = true ↔ Payload s cap bs c := by
  cases c <;> simp [payloadCheck, Payload]

theorem reply_iff (sectors : UInt64) (s : State) (cap : Nat) (c : Cmd) (bs : List UInt8) :
    replyCheck sectors s cap c bs = true ↔ Reply sectors s cap c bs := by
  unfold Reply replyCheck
  rw [← supports_iff, ← layout_iff]
  cases supportsCheck s c <;> cases layoutCheck sectors cap c <;> cases h : s.online <;>
    simp [payload_iff]

theorem response_iff (sectors : UInt64) (s : State) (r : ChainRequest)
    (bs : List UInt8) (n : Nat) :
    checkResponse sectors s r bs n = true ↔ Response sectors s r bs n := by
  simp [checkResponse, Response, channel_iff, reply_iff, and_assoc]

theorem payload_last (s : State) (cap : Nat) (bs : List UInt8) (c : Cmd)
    (h : Payload s cap bs c) : bs.getLast? = some 0 := by
  cases c <;> simp [Payload] at h <;> simp [h]

theorem compatible (sectors : UInt64) (s : State) (r : ChainRequest) (bs : List UInt8)
    (n : Nat) (hd : (flatRanges r.writable).Nodup) (h : Response sectors s r bs n) :
    Accept r bs n := by
  obtain ⟨⟨_, hp, hu⟩, rfl, hl, reply⟩ := h
  refine ⟨r.observe_commit _ _ hd ⟨hl.symm, Nat.le_of_eq hl, hl.symm ▸ hu⟩, rfl, hp, ?_⟩
  · rcases reply with ⟨_, h2⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h0⟩
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl (payload_last _ _ _ _ h0)

theorem channel_no_fault (r : ChainRequest) (h : Channel r) (f : DeviceFaultReason) :
    ¬ Fault r f := by
  obtain ⟨hq, hp, hu⟩ := h
  cases f <;> simp [Fault, hq, Nat.ne_of_gt hp, Nat.not_le_of_gt hu]

theorem next_inv (s t : State) (r : ChainRequest) (bs : List UInt8) (n : Nat)
    (hi : Inv s) (h : Next s r bs n t) : Inv t := by
  unfold Next at h
  split at h
  · cases e : parse r.input <;> rw [e] at h <;> simp only [successPost] at h
    case read | getId => exact h.symm ▸ hi
    case write =>
      intro hf
      have hl := h.2.2.1.symm.trans hf
      simpa only [hl, Bool.false_eq_true, ↓reduceIte] using h.2.1
    case flush => exact fun _ => h.2.1.trans h.1.symm
  · exact h.symm ▸ hi

theorem preserves (sectors : UInt64) (s : State) (r : ChainRequest)
    (out : DeviceExecOutcome State) (hi : Inv s) (ha : (contract sectors).Allowed s r out) :
    Inv (chainState out) := by
  cases out with
  | completed t m n =>
    obtain ⟨bs, _, hn, _⟩ := ha
    exact next_inv s t r bs n hi hn
  | faulted t m why =>
    have h : t = s := ha.1.1
    exact h.symm ▸ hi

end LeanVirtio.Device.Block
end
