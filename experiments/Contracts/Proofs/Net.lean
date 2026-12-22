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

public import Contracts.Proofs.Net.Core

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Net
open LeanVirtio LeanVirtio.Transport

def rxRequest (addr cap : Nat) : ChainRequest :=
  ⟨fun _ => 0xee, 0, [], [⟨addr, cap⟩]⟩

def txRequest (bs : List UInt8) : ChainRequest :=
  ⟨fun a => bs[a]?.getD 0, 1, [⟨0, bs.length⟩], []⟩

@[simp] theorem tx_input (bs : List UInt8) : (txRequest bs).input = bs := by
  apply List.ext_getElem
  · simp [ChainRequest.input, readByteStream, txRequest]
  · intro i _ hi
    simp only [ChainRequest.input, txRequest, readByteStream, flatRanges_cons, flatRanges_nil,
      List.append_nil, GuestRange.flat, List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getElem?_eq_getElem hi, Option.getD_some]

/-- Valid RX fragments are disjoint. TX has no writable regions. -/
theorem valid_nodup (r : ChainRequest) (h : Valid r) : (flatRanges r.writable).Nodup := by
  unfold Valid at h
  split at h
  · exact Strong.flatRanges_nodup_of_pairwise_disjoint h.2.1
  · simp [h.2.1]

theorem initial_inv : Inv initial := by simp [Inv, initial]

/-- Use a full-size posted buffer and an actual host arrival. -/
theorem rx_witness (p : Frame) (hp : FrameOK p) : contract.HasWitness model Op.rx := by
  let r := rxRequest 0x2000 1526
  let s : State := ⟨[p], []⟩
  have hs : ProtocolReachable model s := by
    apply ProtocolReachable.host .init
    refine ⟨p, ?_⟩
    change s = arrive initial p
    simp [arrive, hp, s, initial]
  have hv : Valid r := (request_iff r).mp (by decide)
  have hd := valid_nodup r hv
  have hl : 12 + p.length ≤ r.capacity := by
    change 12 + p.length ≤ 1526
    have hmax := hp.2
    omega
  have run := rx_run s r (p := p) (rest := []) rfl rfl rfl hp hl
  have bounds : ConsumerUsedLenSound r.writable (rxBytes p) (12 + p.length) := by
    rw [← rxBytes_length] at hl
    exact ⟨(rxBytes_length _).symm, hl,
      Nat.lt_of_le_of_lt hl (by change 1526 < U32_MOD; decide)⟩
  refine ⟨s, r, _, _, _, hs, rfl, hv, (fun _ => ⟨p, [], rfl, hl⟩), hd, congrArg some run, ?_⟩
  rw [r.observe_commit _ _ hd bounds]
  exact ⟨p, rfl, decode_rxBytes p hp, rfl⟩

/-- Zero used bytes only witness TX when the backend accepts a full frame. -/
theorem tx_witness (p : Frame) (hp : FrameOK p) : contract.HasWitness model Op.tx := by
  let r := txRequest (txBytes p)
  have he : decodeTx r.input = some p := by rw [tx_input, decode_txBytes _ hp]
  have hv : Valid r := ⟨rfl, rfl, ((decodeTx_iff _ _).mp he).1⟩
  have run := tx_run initial r rfl rfl he
  have hr : Ready initial r := by simp [Ready, r, txRequest]
  exact ⟨initial, r, _, _, _, .init, rfl, hv, hr, valid_nodup _ hv, congrArg some run,
    rfl, rfl, p, hp, rfl⟩

theorem net_certified : DeviceLaws contract model where
  profile := rfl
  request_iff := fun _ => request_iff
  response_iff := response_iff
  init := initial_inv
  reset := fun _ => ⟨rfl, initial_inv⟩
  queueReset := fun _ _ hi => ⟨rfl, hi⟩
  lock := fun _ _ hi => ⟨rfl, hi⟩
  host := by
    rintro s t hi ⟨p, rfl⟩
    exact arrive_inv s p hi
  start_iff := start_iff
  ready_start := fun s r _ _ => ready_start s r
  refines := refines
  idle := fun s r _ => idle s r
  preserves := preserves
  noFault := fun s r why _ _ hv hr h => noFault s r why hv hr h.2
  compatible := fun s r bs n _ _ => compatible s r bs n
  nonempty := ⟨Op.rx⟩
  witnesses := by
    let p : Frame := List.replicate 60 0xaa
    have hp : FrameOK p := by simp [FrameOK, p]
    change ∀ op : Op, contract.HasWitness model op
    intro op
    cases op
    · exact rx_witness p hp
    · exact tx_witness p hp

/-! ## FIFO accounting across arbitrary finite, reset-free histories

The three logs record accepted ingress, frames seen in actual RX guest
memory and decoded TX submissions. A chain carries its own memory snapshot.
Host arrivals, polls with no work, faults and completions may interleave. -/

inductive History (M : DeviceModel State) : State → State → List Frame → List Frame → List Frame → Prop where
  | start (s : State) : History M s s [] [] []
  | ingress {s t a d x} (h : History M s t a d x) (p : Frame)
      (admitted : M.HostStep t (arrive t p)) :
      History M s (arrive t p) (a ++ if frameCheck p then [p] else []) d x
  | idle {s t a d x} (h : History M s t a d x) (r : ChainRequest)
      (wait : M.poll t r = none) : History M s t a d x
  | fault {s t a d x u m why} (h : History M s t a d x) (r : ChainRequest)
      (out : M.poll t r = some (.faulted u m why)) : History M s u a d x
  | complete {s t a d x u m n} (h : History M s t a d x) (r : ChainRequest)
      (hd : (flatRanges r.writable).Nodup)
      (out : M.poll t r = some (.completed u m n)) :
      History M s u a (d ++ if r.qIdx = 0 then [(r.observed m n).drop 12] else [])
        (x ++ if r.qIdx = 1 then (decodeTx r.input).toList else [])

/-- Conservation is list equality, so it preserves order and multiplicity.
A pending frame need never be polled. No eventual-delivery claim is made. -/
theorem History.conservation {M : DeviceModel State} (L : DeviceLaws contract M) {s t : State}
    {a d x : List Frame} (h : History M s t a d x) (hi : Inv s) :
    Inv t ∧ s.rx ++ a = d ++ t.rx ∧ t.tx = s.tx ++ x := by
  induction h with
  | start => exact ⟨hi, by simp, by simp⟩
  | ingress h p admitted ih =>
    obtain ⟨ht, hr, hx⟩ := ih
    refine ⟨L.host _ _ ht admitted, ?_, ?_⟩
    · cases hp : frameCheck p <;> simp [arrive, hp, ← List.append_assoc, hr]
    · cases hp : frameCheck p <;> simp [arrive, hp, hx]
  | idle _ _ _ ih => exact ih
  | @fault t a d x u m why _ r out ih =>
    have ha := (L.poll_refines t r ih.1 out).2.1
    have eq : u = t := ha.1.1
    exact eq.symm ▸ ih
  | @complete t a d x u m n _ r hd out ih =>
    obtain ⟨ht, hr, hx⟩ := ih
    obtain ⟨_, ha, hu⟩ := L.poll_refines t r ht out
    obtain ⟨reply, hn⟩ := DeviceContract.observed hd ha
    change Reply t r (r.observed m n) n at reply
    change Next t r (r.observed m n) n u at hn
    refine ⟨hu, ?_⟩
    by_cases hq : r.qIdx = 0
    · rw [Next, ite_eq_left hq] at hn
      simp [hq, hr, hn.1, hn.2, hx]
    · rw [Next, ite_eq_right hq] at hn
      rw [Reply, ite_eq_right hq] at reply
      cases hp : decodeTx r.input with
      | some p =>
        obtain ⟨valid, rfl⟩ := (decodeTx_iff _ _).mp hp
        obtain ⟨rx, tx⟩ := hn.1 valid
        simp [reply.1, rx, tx, hr, hx]
      | none =>
        have invalid : ¬ TxValid r.input := by
          intro hv
          have e := (decodeTx_iff r.input _).mpr ⟨hv, rfl⟩
          rw [hp] at e
          contradiction
        simp [reply.1, hn.2 invalid, hr, hx]

/-! ## Scheduling and observable I/O -/

theorem wait_iff (s : State) (r : ChainRequest) :
    model.poll s r = none ↔ r.qIdx = 0 ∧ s.rx = [] := by
  rw [net_certified.poll_wait_iff]
  change ¬ MayStart s r.qIdx ↔ _
  by_cases hq : r.qIdx = 0 <;> simp [MayStart, hq]

/-- In this profile, 1526 is the sharp uniform capacity guarantee. A
smaller buffer may work for an individual frame. -/
theorem recommended_iff (r : ChainRequest) (hq : r.qIdx = 0) :
    Recommended r ↔ ∀ p : Frame, FrameOK p → 12 + p.length ≤ r.capacity := by
  constructor
  · intro h p hp
    have hmax := hp.2
    have hcap := h hq
    omega
  · intro h _
    have byLength (p : Frame) (len : p.length = 1514) : 12 + 1514 ≤ r.capacity := by
      have hit := h p (by simp [FrameOK, len])
      rw [len] at hit
      exact hit
    exact byLength (List.replicate 1514 0) (List.length_replicate ..)

theorem recommended_ready (s : State) (r : ChainRequest) (hi : Inv s)
    (hs : MayStart s r.qIdx) (size : Recommended r) : Ready s r := by
  intro hq
  cases he : s.rx with
  | nil => exact (hs hq he).elim
  | cons p rest =>
    exact ⟨p, rest, rfl, (recommended_iff r hq).mp size p (hi.1 p (by simp [he]))⟩

/-- Even for an alternative conforming handler the data read from guest
RAM must be exactly the old head, and the tail must remain pending. -/
theorem rx_delivery {s t : State} {r : ChainRequest} {m : ByteMem} {n : Nat}
    (hq : r.qIdx = 0) (hv : Valid r)
    (ha : contract.Allowed s r (.completed t m n)) :
    ∃ p, s.rx = p :: t.rx ∧ t.tx = s.tx ∧ FrameOK p ∧
      decodeRx (r.observed m n) = some p ∧ n = 12 + p.length ∧ n ≤ r.capacity := by
  obtain ⟨hb, hn⟩ := DeviceContract.observed (valid_nodup r hv) ha
  change Reply s r (r.observed m n) n at hb
  change Next s r (r.observed m n) n t at hn
  rw [Reply, ite_eq_left hq] at hb
  rw [Next, ite_eq_left hq] at hn
  obtain ⟨_, len, fit, _, valid, _⟩ := hb
  have hp := valid.2.2.2.2
  refine ⟨_, hn.1, hn.2, hp, (decodeRx_iff _ _).mpr ⟨valid, rfl⟩, ?_, fit⟩
  have hlen := hp.1
  rw [List.length_drop] at hlen ⊢
  omega

/-- This is a one-poll property for structurally valid requests. The fault
and wait cases remain distinct. There is no scheduler fairness premise. -/
theorem completion_iff (s : State) (r : ChainRequest) (hi : Inv s) (hv : Valid r) :
    (∃ t m n, model.poll s r = some (.completed t m n)) ↔ Ready s r := by
  constructor
  · rintro ⟨t, m, n, he⟩ hq
    have ha := (net_certified.poll_refines s r hi he).2.1
    obtain ⟨p, head, _, _, _, len, fit⟩ := rx_delivery hq hv ha
    exact ⟨p, t.rx, head, len ▸ fit⟩
  · exact net_certified.poll_progress s r hi hv

/-- A failed fit never consumes or truncates a frame. This strict policy
returns an error before any memory commit and may cause a transport reset. -/
theorem short_rx (s : State) (r : ChainRequest) {p : Frame} {rest : List Frame}
    (hq : r.qIdx = 0) (hd : r.readable = []) (he : s.rx = p :: rest)
    (small : r.capacity < 12 + p.length) :
    model.poll s r = some (.faulted s r.mem
      (.responseExceedsWritableCapacity (12 + p.length) r.capacity)) := by
  have hs : model.canStart s r.qIdx = true :=
    (start_iff _ _).mpr (fun _ => by simp [he])
  rw [DeviceModel.poll, ite_eq_left hs]
  exact congrArg some (rx_short s r hq hd he small)

/-- Retry exactly the same posted buffer after a host arrival. The result
includes both the complete wire image and non-interference outside used.len. -/
theorem wait_arrive_retry (s : State) (r : ChainRequest) (p : Frame) (empty : s.rx = [])
    (hq : r.qIdx = 0) (hv : Valid r) (hp : FrameOK p) (hl : 12 + p.length ≤ r.capacity) :
    model.poll s r = none ∧
    ∃ m, model.poll (arrive s p) r = some (.completed s m (12 + p.length)) ∧
      r.observed m (12 + p.length) = rxBytes p ∧
      (∀ a, a ∉ (flatRanges r.writable).take (12 + p.length) → m a = r.mem a) := by
  have head : (arrive s p).rx = [p] := by simp [arrive, hp, empty]
  have hs : model.canStart (arrive s p) r.qIdx = true :=
    (start_iff _ _).mpr (fun _ => by simp [head])
  have vr := hv
  rw [Valid, ite_eq_left hq] at vr
  have he := rx_run _ r hq vr.1 head hp hl
  have back : { arrive s p with rx := [] } = s := by
    simp [arrive, hp, empty]
    cases s
    simp_all
  rw [back] at he
  refine ⟨(wait_iff _ _).mpr ⟨hq, empty⟩, _, ?_, ?_,
    (execDeviceProtocolChain_writes_confined protocol _ _ _ _ _ _ _ _ he).1⟩
  · rw [DeviceModel.poll, ite_eq_left hs]
    exact congrArg some he
  · apply r.observe_commit _ _ (valid_nodup _ hv)
    have hmax := hp.2
    rw [← rxBytes_length] at hl
    refine ⟨(rxBytes_length _).symm, hl, ?_⟩
    rw [rxBytes_length]
    unfold U32_MOD
    omega

/-- A valid and an invalid header both return the descriptor with zero
used bytes. Backend acceptance is equivalent to header and frame validity. -/
theorem tx_accepted_iff (s : State) (r : ChainRequest) (hq : r.qIdx = 1)
    (hd : r.writable = []) :
    ∃ t, model.poll s r = some (.completed t r.mem 0) ∧ t.rx = s.rx ∧
      (t.tx = s.tx ++ [r.input.drop 12] ↔ TxValid r.input) ∧
      (t = s ↔ ¬ TxValid r.input) := by
  have hstart : model.canStart s r.qIdx = true := by rw [hq]; rfl
  rw [DeviceModel.poll, ite_eq_left hstart]
  cases he : decodeTx r.input with
  | some p =>
    obtain ⟨hv, hdata⟩ := (decodeTx_iff _ _).mp he
    refine ⟨_, congrArg some (tx_run s r hq hd he), rfl,
      ⟨fun _ => hv, fun _ => by rw [hdata]⟩, ?_⟩
    constructor
    · intro eq
      have hlen := congrArg (fun a : State => a.tx.length) eq
      simp at hlen
    · exact fun h => (h hv).elim
  | none =>
    have bad : ¬ TxValid r.input := by rw [← decodeTx_some, he]; decide
    refine ⟨s, congrArg some (tx_drop s r hq hd he), rfl, ?_, iff_of_true rfl bad⟩
    constructor
    · intro eq
      have hlen := congrArg List.length eq
      simp at hlen
    · exact fun h => (bad h).elim

theorem rejects_tx_sink (M : DeviceModel State)
    (sink : ∀ s (r : ChainRequest) t m n, r.qIdx = 1 →
      M.poll s r = some (.completed t m n) → t.tx = s.tx) :
    ¬ DeviceLaws contract M := by
  intro laws
  obtain ⟨s, r, t, m, n, _, hop, run, effect⟩ := laws.admitted_witness Op.tx
  obtain ⟨_, _, p, _, h⟩ := effect
  rw [sink s r t m n hop run] at h
  have bad := congrArg List.length h
  simp at bad

/-- Conservation from reset. Logs include multiplicities. The scope is
the chain-level model, not all possible external traffic. -/
theorem fifo {s : State} {accepted delivered sent : List Frame}
    (h : History model initial s accepted delivered sent) :
    accepted = delivered ++ s.rx ∧ s.tx = sent := by
  obtain ⟨_, hr, ht⟩ := History.conservation net_certified h initial_inv
  exact ⟨hr, ht⟩

/-- The transmitter strips exactly the header, preserves all ingress
state and leaves guest memory unchanged. No receiver is assumed here. -/
theorem tx_submit (s : State) (r : ChainRequest) (hq : r.qIdx = 1) (hv : Valid r) :
    FrameOK (r.input.drop 12) ∧ model.poll s r =
      some (.completed { s with tx := s.tx ++ [r.input.drop 12] } r.mem 0) := by
  rw [Valid, hq, ite_eq_right (by decide : (1 : Nat) ≠ 0)] at hv
  have hp := (decodeTx_iff r.input (r.input.drop 12)).mpr ⟨hv.2.2, rfl⟩
  have hstart : model.canStart s r.qIdx = true := by rw [hq]; rfl
  rw [DeviceModel.poll, ite_eq_left hstart]
  exact ⟨hv.2.2.frame, congrArg some (tx_run s r hq hv.2.1 hp)⟩

/-- Compose two local endpoints with an explicit, lossless host forwarding
event. The outgoing payload equals the bytes decoded at the other guest.
Nothing in TX alone forces this event to happen. -/
theorem forward_one (sender receiver : State) (tx rx : ChainRequest)
    (qtx : tx.qIdx = 1) (vtx : Valid tx) (qrx : rx.qIdx = 0) (vrx : Valid rx)
    (empty : receiver.rx = []) (size : Recommended rx) :
    ∃ p m, p = tx.input.drop 12 ∧
      model.poll sender tx =
        some (.completed { sender with tx := sender.tx ++ [p] } tx.mem 0) ∧
      model.poll receiver rx = none ∧
      model.poll (arrive receiver p) rx = some (.completed receiver m (12 + p.length)) ∧
      decodeRx (rx.observed m (12 + p.length)) = some p := by
  obtain ⟨hp, submit⟩ := tx_submit sender tx qtx vtx
  have fit := (recommended_iff rx qrx).mp size _ hp
  obtain ⟨wait, m, read, obs, _⟩ :=
    wait_arrive_retry receiver rx _ empty qrx vrx hp fit
  refine ⟨_, m, rfl, submit, wait, read, ?_⟩
  rw [obs, decode_rxBytes _ hp]

/-- An intentionally smaller buffer can still deliver a frame exactly.
The one-byte-short neighbor instead leaves the packet pending on fault. -/
theorem below_recommendation :
    let p := List.replicate 60 (0x41 : UInt8)
    let r := rxRequest 0x1000 72
    let small := rxRequest 0x1000 71
    Valid r ∧ ¬ Recommended r ∧
    (∃ m, model.poll (arrive initial p) r = some (.completed initial m 72) ∧
      r.observed m 72 = rxBytes p) ∧
    Valid small ∧ model.poll (arrive initial p) small =
      some (.faulted (arrive initial p) small.mem (.responseExceedsWritableCapacity 72 71)) := by
  intro p r small
  have hv : Valid r := (request_iff r).mp (by decide)
  have hp : FrameOK p := by simp [FrameOK, p]
  have hw := wait_arrive_retry initial r p rfl rfl hv hp (by decide)
  obtain ⟨m, he, obs, _⟩ := hw.2
  have head : (arrive initial p).rx = [p] := by simp [arrive, initial, hp]
  refine ⟨hv, fun h => ?_, ⟨m, he, obs⟩, (request_iff small).mp (by decide), ?_⟩
  · exact (by decide : ¬ (1526 ≤ 72)) (h rfl)
  · exact short_rx _ small rfl rfl head (by decide)

/-- Demonstrate why a direct call to the upstream total callback is not a
scheduler. The public guarded path has no completion in the same state. -/
theorem raw_idle_is_not_service :
    let r := rxRequest 0x1000 72
    r.run protocol initial = .completed initial r.mem 0 ∧
    model.poll initial r = none ∧ ¬ Reply initial r [] 0 := by
  intro r
  exact ⟨rfl, rfl, by simp [Reply, r, rxRequest, initial]⟩

end LeanVirtio.Device.Net
end
