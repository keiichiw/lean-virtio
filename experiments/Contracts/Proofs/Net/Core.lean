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
public import Contracts.Proofs.Framework

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Net
open LeanVirtio LeanVirtio.Transport

@[simp] theorem frameCheck_iff (p : Frame) : frameCheck p = true ↔ FrameOK p := by
  simp [frameCheck, FrameOK]

@[simp] theorem rxBytes_length (p : Frame) : (rxBytes p).length = 12 + p.length := by
  rw [rxBytes, List.length_append]
  rfl

@[simp] theorem txBytes_length (p : Frame) : (txBytes p).length = 12 + p.length := by
  rw [txBytes, List.length_append]
  rfl

@[simp] theorem txBytes_drop (p : Frame) : (txBytes p).drop 12 = p := rfl
@[simp] theorem rxBytes_drop (p : Frame) : (rxBytes p).drop 12 = p := rfl

theorem decodeTx_iff (bs : List UInt8) (p : Frame) :
    decodeTx bs = some p ↔ TxValid bs ∧ p = bs.drop 12 := by
  simp [decodeTx, decodeFrame, TxValid, and_assoc, eq_comm (a := p)]

theorem decodeRx_iff (bs : List UInt8) (p : Frame) :
    decodeRx bs = some p ↔ RxValid bs ∧ p = bs.drop 12 := by
  simp [decodeRx, decodeFrame, RxValid, and_assoc, eq_comm (a := p)]

@[simp] theorem decode_txBytes (p : Frame) (h : FrameOK p) :
    decodeTx (txBytes p) = some p :=
  (decodeTx_iff _ _).mpr ⟨⟨rfl, rfl, rfl, rfl, h⟩, rfl⟩

@[simp] theorem decode_rxBytes (p : Frame) (h : FrameOK p) :
    decodeRx (rxBytes p) = some p :=
  (decodeRx_iff _ _).mpr ⟨⟨rfl, rfl, rfl, rfl, h⟩, rfl⟩

/-- Nonzero, irrelevant header hints do not affect transmitted data. -/
theorem tx_ignores_hints (p : Frame) (hp : FrameOK p)
    (b2 b3 b4 b5 b6 b7 b8 b9 : UInt8) :
    decodeTx ([0,0,b2,b3,b4,b5,b6,b7,b8,b9,0,0] ++ p) = some p :=
  (decodeTx_iff _ _).mpr ⟨⟨rfl, rfl, rfl, rfl, hp⟩, rfl⟩

/-- The two directions are disjoint even for otherwise valid frames. -/
theorem header_direction (p : Frame) :
    decodeTx (rxBytes p) = none ∧ decodeRx (txBytes p) = none :=
  ⟨rfl, rfl⟩

/-- Reject an incomplete header, a short Ethernet frame, a checksum request,
GSO and a nonzero upper byte of num_buffers. -/
theorem wire_rejections :
    let p := List.replicate 14 (0xaa : UInt8)
    decodeTx [0,0,0,0,0,0,0,0,0,0,0] = none ∧
    decodeTx (txBytes (List.replicate 13 0)) = none ∧
    decodeTx ([1,0,0,0,0,0,0,0,0,0,0,0] ++ p) = none ∧
    decodeTx ([0,1,0,0,0,0,0,0,0,0,0,0] ++ p) = none ∧
    decodeTx ([0,0,0,0,0,0,0,0,0,0,0,1] ++ p) = none := by decide

theorem start_iff (s : State) (q : Nat) : canStart s q = true ↔ MayStart s q := by
  by_cases h : q = 0 <;> simp [canStart, MayStart, h]

theorem ready_start (s : State) (r : ChainRequest) (h : Ready s r) : MayStart s r.qIdx := by
  intro hq
  obtain ⟨_, _, e, _⟩ := h hq
  simp [e]

theorem TxValid.frame {bs : List UInt8} (h : TxValid bs) : FrameOK (bs.drop 12) := by
  obtain ⟨_, _, _, _, hp⟩ := h
  exact hp

theorem decodeTx_some (bs : List UInt8) : (decodeTx bs).isSome = true ↔ TxValid bs := by
  simp [Option.isSome_iff_exists, decodeTx_iff]

theorem request_iff (r : ChainRequest) : checkRequest r = true ↔ Valid r := by
  unfold checkRequest Valid
  split <;> simp [decodeTx_some, Strong.pairwiseDisjointBool_iff, and_assoc]

theorem response_iff (s : State) (r : ChainRequest) (bs : List UInt8) (n : Nat) :
    checkResponse s r bs n = true ↔ Reply s r bs n := by
  unfold checkResponse Reply
  split
  · by_cases h : RxValid bs
    · have he := (decodeRx_iff bs (bs.drop 12)).mpr ⟨h, rfl⟩
      simp [he, h, and_assoc]
    · have he : decodeRx bs = none := by
        cases eq : decodeRx bs with
        | none => rfl
        | some p => exact (h ((decodeRx_iff _ _).mp eq).1).elim
      simp [he, h]
  · simp [and_assoc]

theorem compatible (s : State) (r : ChainRequest) (bs : List UInt8) (n : Nat)
    (hd : (flatRanges r.writable).Nodup) (h : Reply s r bs n) : Accept r bs n := by
  unfold Reply at h
  unfold Accept
  split at h
  next hq =>
    obtain ⟨_, he, hl, hu, hv, _⟩ := h
    rw [ite_eq_left hq]
    subst n
    exact ⟨r.observe_commit _ _ hd ⟨rfl, hl, hu⟩, rfl, (decodeRx_iff _ _).mpr ⟨hv, rfl⟩⟩
  next hq =>
    obtain ⟨_, _, rfl, rfl⟩ := h
    rw [ite_eq_right hq]
    exact ⟨rfl, rfl, rfl⟩

theorem noFault (s : State) (r : ChainRequest) (why : DeviceFaultReason)
    (hv : Valid r) (hr : Ready s r) : ¬ Fault s r why := by
  unfold Valid at hv
  split at hv
  next hq =>
    obtain ⟨p, rest, he, hl⟩ := hr hq
    cases why <;> simp [Fault, hq, hv.1, he]
    all_goals intros; omega
  next hq =>
    cases why <;> simp [Fault, hv.1, hv.2.1]
    exact fun e _ => e

theorem arrive_inv (s : State) (p : Frame) (h : Inv s) : Inv (arrive s p) := by
  unfold arrive
  split
  next hp =>
    refine ⟨?_, h.2⟩
    intro f hf
    rcases List.mem_append.mp hf with ha | hb
    · exact h.1 _ ha
    · rw [List.mem_singleton.mp hb]
      exact (frameCheck_iff _).mp hp
  next => exact h

theorem preserves (s : State) (r : ChainRequest) (out : DeviceExecOutcome State)
    (hi : Inv s) (ha : contract.Allowed s r out) : Inv (chainState out) := by
  cases out with
  | faulted t m why =>
    have h : t = s := ha.1.1
    exact h.symm ▸ hi
  | completed t m n =>
    obtain ⟨bs, _, h, _⟩ := ha
    change Next s r bs n t at h
    change Inv t
    unfold Next at h
    split at h
    · refine ⟨fun f hf => hi.1 f ?_, h.2.symm ▸ hi.2⟩
      rw [h.1]
      exact List.mem_cons_of_mem _ hf
    · by_cases hv : TxValid r.input
      · obtain ⟨hrx, htx⟩ := h.1 hv
        refine ⟨hrx.symm ▸ hi.1, ?_⟩
        intro f hf
        rw [htx] at hf
        rcases List.mem_append.mp hf with ha | hb
        · exact hi.2 _ ha
        · rw [List.mem_singleton.mp hb]
          exact hv.frame
      · rw [h.2 hv]
        exact hi

theorem idle (s : State) (r : ChainRequest) (h : ¬ MayStart s r.qIdx) :
    chainState (r.run protocol s) = s := by
  have hq : r.qIdx = 0 := by
    apply Classical.byContradiction; intro hq
    exact h (fun e => (hq e).elim)
  have hr : s.rx = [] := by
    apply Classical.byContradiction; intro hn
    exact h (fun _ => hn)
  by_cases hrd : r.readable = [] <;>
    simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hr, hrd, chainState, U32_MOD]

theorem rx_run (s : State) (r : ChainRequest) {p : Frame} {rest : List Frame}
    (hq : r.qIdx = 0) (hd : r.readable = []) (he : s.rx = p :: rest) (hp : FrameOK p)
    (hl : 12 + p.length ≤ r.capacity) :
    r.run protocol s = .completed { s with rx := rest }
      (writeConsumerStream r.mem r.writable (rxBytes p)) (12 + p.length) := by
  have hu : ¬ U32_MOD ≤ 12 + p.length := by
    have hmax := hp.2
    unfold U32_MOD
    omega
  unfold ChainRequest.capacity at hl
  simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hd, he,
    Nat.not_lt_of_ge hl, hu]

theorem rx_short (s : State) (r : ChainRequest) {p : Frame} {rest : List Frame}
    (hq : r.qIdx = 0) (hd : r.readable = []) (he : s.rx = p :: rest)
    (hl : r.capacity < 12 + p.length) :
    r.run protocol s = .faulted s r.mem
      (.responseExceedsWritableCapacity (12 + p.length) r.capacity) := by
  unfold ChainRequest.capacity at hl ⊢
  simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hd, he, hl]

theorem tx_run (s : State) (r : ChainRequest) (hq : r.qIdx = 1) (hd : r.writable = [])
    {p : Frame} (hp : decodeTx r.input = some p) :
    r.run protocol s = .completed { s with tx := s.tx ++ [p] } r.mem 0 := by
  unfold ChainRequest.input at hp
  simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hd, hp,
    writeConsumerStream, writeConsumerBytes, U32_MOD]

theorem tx_drop (s : State) (r : ChainRequest) (hq : r.qIdx = 1) (hd : r.writable = [])
    (hp : decodeTx r.input = none) :
    r.run protocol s = .completed s r.mem 0 := by
  unfold ChainRequest.input at hp
  simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hd, hp,
    writeConsumerStream, writeConsumerBytes, U32_MOD]

private theorem tx_allowed (s t : State) (r : ChainRequest) (hq : r.qIdx = 1)
    (hd : r.writable = []) (hn : Next s r [] 0 t) :
    contract.Allowed s r (.completed t r.mem 0) := by
  refine ⟨[], ?_, hn, ⟨rfl, Nat.zero_le _, by decide⟩, ?_⟩
  · change Reply s r [] 0
    simp [Reply, hq, hd]
  · rw [hd]; rfl

theorem refines (s : State) (r : ChainRequest) (hi : Inv s) (hs : MayStart s r.qIdx) :
    contract.Allowed s r (r.run protocol s) := by
  by_cases hq : r.qIdx = 0
  · by_cases hd : r.readable = []
    · cases he : s.rx with
      | nil => exact (hs hq he).elim
      | cons p rest =>
        have hp := hi.1 p (by rw [he]; simp)
        by_cases hl : 12 + p.length ≤ r.capacity
        · rw [rx_run s r hq hd he hp hl]
          have hu : 12 + p.length < U32_MOD := by
            have hmax := hp.2
            unfold U32_MOD
            omega
          have hv := ((decodeRx_iff _ _).mp (decode_rxBytes p hp)).1
          refine ⟨rxBytes p, ?_, ?_, ⟨(rxBytes_length p).symm, ?_, ?_⟩, rfl⟩
          · change Reply s r (rxBytes p) _
            simp [Reply, hq, hd, he, hl, hu, hv]
          · change Next s r (rxBytes p) (12 + p.length) { s with rx := rest }
            simp [Next, hq, he]
          · rw [rxBytes_length]; exact hl
          · rw [rxBytes_length]; exact hu
        · have small := Nat.lt_of_not_ge hl
          rw [rx_short s r hq hd he small]
          exact ⟨⟨rfl, hq, hd, rfl, p, rest, he, rfl, small⟩, rfl⟩
    · have e : r.run protocol s = .faulted s r.mem (.forbiddenReadableBuffers r.input.length) := by
        simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hd, ChainRequest.input]
      rw [e]
      exact ⟨⟨rfl, hq, hd, rfl⟩, rfl⟩
  · by_cases ht : r.qIdx = 1
    · by_cases hd : r.writable = []
      · cases he : decodeTx r.input with
        | none =>
          rw [tx_drop s r ht hd he]
          have bad : ¬ TxValid r.input := by
            rw [← decodeTx_some, he]
            decide
          apply tx_allowed _ _ _ ht hd
          simp [Next, ht, bad]
        | some p =>
          rw [tx_run s r ht hd he]
          obtain ⟨hv, heq⟩ := (decodeTx_iff _ _).mp he
          apply tx_allowed _ _ _ ht hd
          simp [Next, ht, hv, heq]
      · have e : r.run protocol s = .faulted s r.mem (.forbiddenWritableBuffers r.capacity) := by
          simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, ht, hd, ChainRequest.capacity]
        rw [e]
        exact ⟨⟨rfl, ht, hd, rfl⟩, rfl⟩
    · have e : r.run protocol s = .faulted s r.mem (.unexpectedQueue r.qIdx) := by
        simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, ht]
      rw [e]
      exact ⟨⟨rfl, rfl, hq, ht⟩, rfl⟩

end LeanVirtio.Device.Net
end
