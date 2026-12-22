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

public import Contracts.Proofs.Block.Basic

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Block
open LeanVirtio LeanVirtio.Transport

theorem success_sound (sectors : UInt64) (s : State) (cap : Nat) (c : Cmd)
    (hp : 0 < cap) (hl : Layout sectors cap c) :
    let out := success s cap c
    out.2.length = cap ∧ Payload s cap out.2 c ∧ successPost s out.1 c := by
  cases c <;> simp [Layout, success, Payload, successPost, written, synced] at hl ⊢
  case read => omega
  case write => exact hl.1.symm
  case flush => exact hl.symm
  case getId => rw [hl]; rfl

theorem failure_length (cap : Nat) (status : UInt8) (hp : 0 < cap) :
    (failure cap status).length = cap := by
  simp only [failure, List.length_append, List.length_replicate, List.length_singleton]
  omega

@[simp] theorem failure_last (cap : Nat) (status : UInt8) :
    (failure cap status).getLast? = some status := by simp [failure]

theorem execute_sound (sectors : UInt64) (s : State) (r : ChainRequest)
    (hp : 0 < r.capacity) :
    let out := execute sectors s r.capacity (parse r.input)
    out.2.length = r.capacity ∧ Reply sectors s r.capacity (parse r.input) out.2 ∧
      Next s r out.2 r.capacity out.1 := by
  dsimp only [execute]
  split
  next hs =>
    have h := (supports_iff _ _).mp hs
    split
    next good =>
      obtain ⟨hl, ho⟩ := Bool.and_eq_true _ _ |>.mp good
      have hl' := (layout_iff _ _ _).mp hl
      obtain ⟨len, data, post⟩ := success_sound sectors s r.capacity _ hp hl'
      refine ⟨len, Or.inr (Or.inr ⟨h, hl', ho, data⟩), ?_⟩
      rw [Next, ite_eq_left (payload_last _ _ _ _ data)]
      exact post
    next bad =>
      have why : ¬ Layout sectors r.capacity (parse r.input) ∨ s.online = false := by
        by_cases hl : layoutCheck sectors r.capacity (parse r.input) = true
        · exact Or.inr (by simpa [hl] using bad)
        · exact Or.inl (mt (layout_iff _ _ _).mpr hl)
      exact ⟨failure_length _ _ hp, Or.inr (Or.inl ⟨h, why, failure_last _ _⟩),
        by simp [Next]⟩
  next hs =>
    exact ⟨failure_length _ _ hp, Or.inl ⟨mt (supports_iff _ _).mpr hs, failure_last _ _⟩,
      by simp [Next]⟩

/-- The checked executor takes neither length-fault branch. -/
theorem run_channel (sectors : UInt64) (s : State) (r : ChainRequest) (hc : Channel r) :
    let out := execute sectors s r.capacity (parse r.input)
    r.run (protocol sectors) s =
      .completed out.1 (writeConsumerStream r.mem r.writable out.2) r.capacity := by
  obtain ⟨hq, hp, hu⟩ := hc
  have len := (execute_sound sectors s r hp).1
  have h0 := Nat.ne_of_gt hp
  unfold ChainRequest.capacity ChainRequest.input at *
  simp only [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, ne_eq,
    not_true_eq_false, ↓reduceIte, h0, Nat.not_le_of_gt hu, len, gt_iff_lt, Nat.lt_irrefl]

theorem refines (sectors : UInt64) (s : State) (r : ChainRequest) :
    (contract sectors).Allowed s r (r.run (protocol sectors) s) := by
  by_cases hq : r.qIdx = 0
  · by_cases hz : r.capacity = 0
    · have e : r.run (protocol sectors) s = .faulted s r.mem .zeroWritableCapacity := by
        unfold ChainRequest.capacity at hz
        simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hz]
      rw [e]
      exact ⟨⟨rfl, hq, hz⟩, rfl⟩
    by_cases hu : r.capacity < U32_MOD
    · have hc : Channel r := ⟨hq, Nat.pos_of_ne_zero hz, hu⟩
      rw [run_channel sectors s r hc]
      obtain ⟨hl, hr, hn⟩ := execute_sound sectors s r hc.2.1
      exact ⟨_, ⟨hc, rfl, hl, hr⟩, hn, ⟨hl.symm, Nat.le_of_eq hl, hl.symm ▸ hu⟩, rfl⟩
    · have hb := Nat.le_of_not_gt hu
      have e : r.run (protocol sectors) s =
          .faulted s r.mem (.responseLengthOverflow32 r.capacity) := by
        unfold ChainRequest.capacity at hz hb ⊢
        simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq, hz, hb]
      rw [e]
      exact ⟨⟨rfl, hq, hb, rfl⟩, rfl⟩
  · have e : r.run (protocol sectors) s = .faulted s r.mem (.unexpectedQueue r.qIdx) := by
      simp [ChainRequest.run, execDeviceProtocolChain, protocol, handle, hq]
    rw [e]
    exact ⟨⟨rfl, rfl, hq⟩, rfl⟩

/-- Readiness to complete is independent of backend health. This also applies
to well-addressed chains containing malformed or unsupported commands. -/
theorem completion_iff (sectors : UInt64) (s : State) (r : ChainRequest) :
    (∃ t m n, r.run (protocol sectors) s = .completed t m n) ↔ Channel r := by
  constructor
  · rintro ⟨_, _, _, he⟩
    have ha := refines sectors s r
    rw [he] at ha
    obtain ⟨_, hr, _⟩ := ha
    exact hr.1
  · exact fun hc => ⟨_, _, _, run_channel sectors s r hc⟩

theorem run_success (sectors : UInt64) (s : State) (r : ChainRequest)
    (hv : Valid sectors s r) (ho : s.online = true) :
    let out := success s r.capacity (parse r.input)
    r.run (protocol sectors) s =
      .completed out.1 (writeConsumerStream r.mem r.writable out.2) r.capacity := by
  rw [run_channel sectors s r hv.1]
  simp only [execute, (supports_iff _ _).mpr hv.2.1, (layout_iff _ _ _).mpr hv.2.2,
    ho, Bool.and_self, ↓reduceIte]

/-! ## Storage guarantees for every permitted completion

Status is read from post-execution guest memory, including when the status
byte occupies its own descriptor. There is no assumption about the handler. -/

structure ObservedOK (sectors : UInt64) (s : State) (r : ChainRequest)
    (t : State) (m : ByteMem) (n : Nat) : Prop where
  nodup : (flatRanges r.writable).Nodup
  allowed : (contract sectors).Allowed s r (.completed t m n)
  ok : (r.observed m n).getLast? = some 0

variable {sectors a : UInt64} {s t u : State} {r q : ChainRequest}
  {m m' : ByteMem} {n n' : Nat} {body : List UInt8}

theorem failed_unchanged (hd : (flatRanges r.writable).Nodup)
    (ha : (contract sectors).Allowed s r (.completed t m n))
    (herr : (r.observed m n).getLast? ≠ some 0) : t = s := by
  have hn : Next s r (r.observed m n) n t := (DeviceContract.observed hd ha).2
  simpa only [Next, ite_eq_right herr] using hn

namespace ObservedOK

theorem spec (h : ObservedOK sectors s r t m n) :
    Valid sectors s r ∧ s.online = true ∧ n = r.capacity ∧
    Payload s r.capacity (r.observed m n) (parse r.input) ∧
    successPost s t (parse r.input) := by
  obtain ⟨hr, hn⟩ := DeviceContract.observed h.nodup h.allowed
  change Response sectors s r (r.observed m n) n at hr
  change Next s r (r.observed m n) n t at hn
  rw [Next, ite_eq_left h.ok] at hn
  obtain ⟨hc, he, _, reply⟩ := hr
  rcases reply with ⟨_, bad⟩ | ⟨_, _, bad⟩ | ⟨hs, hl, ho, hp⟩
  · rw [h.ok] at bad
    contradiction
  · rw [h.ok] at bad
    contradiction
  · exact ⟨⟨hc, hs, hl⟩, ho, he, hp, hn⟩

theorem write (h : ObservedOK sectors s r t m n) (hw : parse r.input = .write a body) :
    readBytes t.live (a.toNat * 512) body.length = body ∧
    (∀ i, i < a.toNat * 512 ∨ a.toNat * 512 + body.length ≤ i → t.live i = s.live i) ∧
    t.stable = (if s.flush then s.stable else t.live) ∧
    t.flush = s.flush ∧ t.online = s.online := by
  have post := h.spec.2.2.2.2
  rw [hw, successPost] at post
  refine ⟨?_, ?_, post.2⟩
  · rw [post.1, readBytes_writeBytes]
  · intro i hi
    rw [post.1, writeBytes_frame _ _ _ _ hi]

/-- The capacity bound is on the end of the transfer, including its final sector. -/
theorem write_within_capacity (h : ObservedOK sectors s r t m n)
    (hw : parse r.input = .write a body) :
    a.toNat * 512 + body.length ≤ sectors.toNat * 512 := by
  have hl := h.spec.1.2.2
  rw [hw, Layout] at hl
  obtain ⟨_, align, fit⟩ := hl
  omega

/-- Two successful commands on the same sector and length return the written
data followed by the status byte, even before a cache flush. -/
theorem write_read (h : ObservedOK sectors s r t m n) (hw : parse r.input = .write a body)
    (h' : ObservedOK sectors t q u m' n') (hr : parse q.input = .read a)
    (hlen : q.capacity = body.length + 1) :
    q.observed m' n' = body ++ [0] ∧ n' = body.length + 1 ∧ u = t := by
  obtain ⟨_, _, hn, hp, post⟩ := h'.spec
  rw [hr, Payload, hlen, Nat.add_sub_cancel, (h.write hw).1] at hp
  rw [hr, successPost] at post
  exact ⟨hp, hn.trans hlen, post⟩

theorem writethrough_crash (h : ObservedOK sectors s r t m n)
    (hw : parse r.input = .write a body) (hmode : s.flush = false) :
    readBytes (crash t).live (a.toNat * 512) body.length = body := by
  obtain ⟨live, _, stable, _⟩ := h.write hw
  change readBytes t.stable _ _ = _
  rw [stable, hmode]
  exact live

/-- A power loss immediately after a successful FLUSH preserves the entire
pre-FLUSH live image. This does not assume a clean cache before FLUSH. -/
theorem flush_crash (h : ObservedOK sectors s r t m n) (hf : parse r.input = .flush) :
    (crash t).live = s.live := by
  have post := h.spec.2.2.2.2
  rw [hf, successPost] at post
  exact post.2.1

theorem write_flush_crash (h : ObservedOK sectors s r t m n)
    (hw : parse r.input = .write a body) (h' : ObservedOK sectors t q u m' n')
    (hf : parse q.input = .flush) :
    readBytes (crash u).live (a.toNat * 512) body.length = body := by
  rw [h'.flush_crash hf]
  exact (h.write hw).1

end ObservedOK

end LeanVirtio.Device.Block
end
