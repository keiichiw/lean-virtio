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

public import Contracts.Proofs.Block.Semantics

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device.Block
open LeanVirtio LeanVirtio.Transport

private theorem witness_of_success {sectors : UInt64} {op : Op} {s : State} {r : ChainRequest}
    {c : Cmd} (reach : ProtocolReachable (model sectors) s) (hv : Valid sectors s r)
    (ho : s.online = true) (hd : (flatRanges r.writable).Nodup)
    (hp : parse r.input = c) (hop : opcode c = some op)
    (he : Effect op s (success s r.capacity c).1 r.capacity (success s r.capacity c).2) :
    (contract sectors).HasWitness (model sectors) op := by
  have run := run_success sectors s r hv ho
  have len := (success_sound sectors s _ _ hv.1.2.1 hv.2.2).1
  rw [hp] at run len
  refine ⟨s, r, _, _, _, reach, (congrArg opcode hp).trans hop, hv, trivial, hd, congrArg some run, ?_⟩
  rw [r.observe_commit _ _ hd ⟨len.symm, Nat.le_of_eq len, len.symm ▸ hv.1.2.2⟩]
  exact he

namespace Example
set_option maxRecDepth 4096
def body : List UInt8 := List.replicate 512 0x5a
def start := configure initial true
def dirty := written start 0 body

theorem start_reachable (sectors : UInt64) : ProtocolReachable (model sectors) start := by
  exact .lock .init (featureBit VIRTIO_F_VERSION_1 ||| featureBit 9)

theorem write_valid (sectors : UInt64) (pos : 0 < sectors.toNat) :
    Valid sectors start (request 1 0 body 1) := by
  refine ⟨⟨rfl, by rw [request_capacity]; decide, by rw [request_capacity]; decide⟩, ?_⟩
  rw [request_input, parse, decode_encode]
  change True ∧ 1 = 1 ∧ body.length % 512 = 0 ∧ (0 : UInt64).toNat + body.length / 512 ≤ _
  exact ⟨trivial, rfl, rfl, pos⟩

theorem dirty_reachable (sectors : UInt64) (pos : 0 < sectors.toNat) :
    ProtocolReachable (model sectors) dirty := by
  have h := ProtocolReachable.step (start_reachable sectors) (request 1 0 body 1)
  have run := run_success sectors start _ (write_valid sectors pos) rfl
  rw [request_input, parse, decode_encode] at run
  change ProtocolReachable (model sectors)
    (chainState ((request 1 0 body 1).run (protocol sectors) start)) at h
  rw [run] at h
  exact h

theorem different : dirty.stable ≠ dirty.live := by
  intro eq
  have h := congrFun eq 0
  change (0 : UInt8) = 0x5a at h
  contradiction

theorem witnesses (sectors : UInt64) (pos : 0 < sectors.toNat) :
    ∀ op : Op, (contract sectors).HasWitness (model sectors) op := by
  intro op
  have hs := start_reachable sectors
  have hd := dirty_reachable sectors pos
  cases op with
  | write =>
    have p : parse (request 1 0 body 1).input = .write 0 body := by
      rw [request_input, parse, decode_encode]; rfl
    exact witness_of_success hs (write_valid sectors pos) rfl (request_nodup ..)
      p rfl ⟨rfl, rfl, Ne.symm different⟩
  | read =>
    have p : parse (request 0 0 [] 513).input = .read 0 := by
      rw [request_input, parse, decode_encode]; rfl
    have valid : Valid sectors dirty (request 0 0 [] 513) := by
      refine ⟨⟨rfl, by rw [request_capacity]; decide, by rw [request_capacity]; decide⟩, ?_⟩
      rw [p]
      exact ⟨trivial, Nat.zero_lt_succ _, rfl, pos⟩
    refine witness_of_success hd valid rfl (request_nodup ..) p rfl ⟨?_, Nat.le_refl _, rfl⟩
    change (readBytes dirty.live 0 512 ++ [0]).getLast? = some 0
    simp
  | flush =>
    have p : parse (request 4 0 [] 1).input = .flush := by
      rw [request_input, parse, decode_encode]; rfl
    have valid : Valid sectors dirty (request 4 0 [] 1) := by
      refine ⟨⟨rfl, by rw [request_capacity]; decide, by rw [request_capacity]; decide⟩, ?_⟩
      rw [p]
      exact ⟨rfl, rfl⟩
    exact witness_of_success hd valid rfl (request_nodup ..) p rfl ⟨rfl, rfl, different, rfl⟩
  | getId =>
    have p : parse (request 8 0 [] 21).input = .getId := by
      rw [request_input, parse, decode_encode]; rfl
    have valid : Valid sectors start (request 8 0 [] 21) := by
      refine ⟨⟨rfl, by rw [request_capacity]; decide, by rw [request_capacity]; decide⟩, ?_⟩
      rw [p]
      exact ⟨trivial, rfl⟩
    exact witness_of_success hs valid rfl (request_nodup ..) p rfl ⟨rfl, rfl, rfl⟩

end Example

/-- Every positive capacity admits all four operations with observable success. -/
theorem block_certified (sectors : UInt64) (pos : 0 < sectors.toNat) :
    DeviceLaws (contract sectors) (model sectors) where
  profile := rfl
  request_iff := request_iff sectors
  response_iff := response_iff sectors
  init := fun _ => rfl
  reset := fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  queueReset := fun _ _ hi => ⟨rfl, hi⟩
  lock := fun _ _ _ => ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  host := by
    intro s t hi act
    cases act with
    | availability => exact hi
    | powerLoss => exact fun _ => rfl
  start_iff := fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  ready_start := fun _ _ _ _ _ => trivial
  idle := fun _ _ _ h => (h trivial).elim
  refines := fun s r _ _ => refines sectors s r
  preserves := preserves sectors
  noFault := fun _ r f _ _ hv _ h => channel_no_fault r hv.1 f h.2
  compatible := fun s r bs n _ _ => compatible sectors s r bs n
  nonempty := ⟨Op.read⟩
  witnesses := Example.witnesses sectors pos

/-- Completion alone is not evidence of I/O success. The bidirectional
criterion applies to any permitted result and uses the guest-visible status. -/
theorem status_ok_iff {sectors : UInt64} {s t : State} {r : ChainRequest}
    {m : ByteMem} {n : Nat} (hd : (flatRanges r.writable).Nodup)
    (ha : (contract sectors).Allowed s r (.completed t m n)) :
    (r.observed m n).getLast? = some 0 ↔ Valid sectors s r ∧ s.online = true := by
  constructor
  · intro h
    have spec := (ObservedOK.mk hd ha h).spec
    exact ⟨spec.1, spec.2.1⟩
  · rintro ⟨⟨_, hs, hl⟩, ho⟩
    have hr : Response sectors s r (r.observed m n) n := (DeviceContract.observed hd ha).1
    rcases hr.2.2.2 with ⟨h, _⟩ | ⟨_, h | h, _⟩ | ⟨_, _, _, h⟩
    · exact (h hs).elim
    · exact (h hl).elim
    · rw [ho] at h; contradiction
    · exact payload_last _ _ _ _ h

/-- Use the status criterion for the actual executor, with no reachability
assumption. The storage theorems in ObservedOK now apply directly. -/
theorem serves_ok (sectors : UInt64) (s : State) (r : ChainRequest)
    (hd : (flatRanges r.writable).Nodup) (hv : Valid sectors s r) (ho : s.online = true) :
    ∃ t m n, r.run (protocol sectors) s = .completed t m n ∧ ObservedOK sectors s r t m n := by
  obtain ⟨t, m, n, he⟩ := (completion_iff sectors s r).mpr hv.1
  have ha := refines sectors s r
  rw [he] at ha
  exact ⟨_, _, _, he, hd, ha, (status_ok_iff hd ha).mpr ⟨hv, ho⟩⟩

/-- A healthy request with an unavailable backend still completes, reports
IOERR at the end of the chain and leaves storage untouched. -/
theorem offline_ioerr (sectors : UInt64) (s : State) (r : ChainRequest)
    (hd : (flatRanges r.writable).Nodup) (hv : Valid sectors s r) (ho : s.online = false) :
    ∃ m, r.run (protocol sectors) s = .completed s m r.capacity ∧
      (r.observed m r.capacity).getLast? = some 1 := by
  have he := run_channel sectors s r hv.1
  simp only [execute, (supports_iff _ _).mpr hv.2.1, ho, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at he
  refine ⟨_, he, ?_⟩
  have hl := failure_length r.capacity 1 hv.1.2.1
  rw [r.observe_commit _ _ hd ⟨hl.symm, Nat.le_of_eq hl, hl.symm ▸ hv.1.2.2⟩]
  exact failure_last _ _

/-- An implementation returning only errors cannot satisfy the block
contract even if it never faults and always reports the expected length. -/
theorem rejects_only_errors (sectors : UInt64) (M : DeviceModel State)
    (herr : ∀ s (r : ChainRequest) t m n, M.poll s r = some (.completed t m n) →
      (r.observed m n).getLast? ≠ some 0) : ¬ DeviceLaws (contract sectors) M := by
  intro laws
  obtain ⟨s, r, t, m, n, _, _, _, _, _, run, effect⟩ := laws.witnesses Op.write
  exact herr s r t m n run effect.1

/-- A zero-sector disk may implement the handler safely. It cannot witness
a full-sector READ, which this profile explicitly requires for certification. -/
theorem block_certified_iff (sectors : UInt64) :
    DeviceLaws (contract sectors) (model sectors) ↔ 0 < sectors.toNat := by
  refine ⟨?_, block_certified sectors⟩
  intro laws
  obtain ⟨s, r, t, m, n, _, op, hv, _, hd, run, effect⟩ := laws.witnesses Op.read
  have ha := refines sectors s r
  rw [show r.run (protocol sectors) s = .completed t m n from
    (((model sectors).poll_some_iff _ _ _).mp run).2] at ha
  have spec := (ObservedOK.mk hd ha effect.1).spec
  have hn := spec.2.2.1
  have hl := spec.1.2.2
  have hp : 513 ≤ n := effect.2.1
  change opcode (parse r.input) = some .read at op
  cases hc : parse r.input <;> rw [hc] at op hl <;> simp [opcode, Layout] at op hl
  have hcap := fits_bytes hl.2
  omega

/-- Under a profile-valid transport configuration the two independent
invariants hold on every finite standard bridge trace. Capacity publication
and negotiation of the advertised feature set are separate setup obligations. -/
theorem block_mmio_trace (sectors : UInt64) (pos : 0 < sectors.toNat)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem) (acts : List MmioDeviceAction)
    (hc : DeviceProfileMmioConfigProp profile cfg) :
    let ds := (runMmioDeviceTrace (protocol sectors) cfg pol
      (initMmioDeviceState (protocol sectors) cfg mem) acts).1
    MmioDeviceInv (protocol sectors) cfg ds ∧ Inv ds.devState :=
  (block_certified sectors pos).mmio_trace cfg pol mem acts hc

theorem block_pci_trace (sectors : UInt64) (pos : 0 < sectors.toNat)
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem) (acts : List PciDeviceAction)
    (hc : DeviceProfilePciConfigProp profile cfg) :
    let ds := (runPciDeviceTrace (protocol sectors) cfg pol
      (initPciDeviceState (protocol sectors) cfg mem) acts).1
    PciDeviceInv (protocol sectors) cfg ds ∧ Inv ds.devState :=
  (block_certified sectors pos).pci_trace cfg pol mem acts hc

theorem ObservedOK.flush_status {sectors : UInt64} {s t : State} {r : ChainRequest}
    {m : ByteMem} {n : Nat} (h : ObservedOK sectors s r t m n)
    (hp : parse r.input = .flush) : r.observed m n = [0] := by
  have hb := h.spec.2.2.2.1
  rw [hp, Payload] at hb
  exact hb

/-- End-to-end at the chain layer, with fresh guest buffers per command.
No assumption about the three statuses: they follow from validity and
availability. Each command consumes the state returned by its predecessor. -/
theorem write_read_flush (sectors a : UInt64) (data : List UInt8) (s : State)
    (hf : s.flush = true) (ho : s.online = true)
    (fit : Fits sectors a data.length) (hu : data.length + 1 < U32_MOD) :
    let w := request 1 a data 1
    let r := request 0 a [] (data.length + 1)
    let f := request 4 0 [] 1
    ∃ t u mw mr mf,
      w.run (protocol sectors) s = .completed t mw 1 ∧ w.observed mw 1 = [0] ∧
      t.stable = s.stable ∧
      r.run (protocol sectors) t = .completed t mr (data.length + 1) ∧
      r.observed mr (data.length + 1) = data ++ [0] ∧
      f.run (protocol sectors) t = .completed u mf 1 ∧ f.observed mf 1 = [0] ∧
      readBytes (crash u).live (a.toNat * 512) data.length = data := by
  intro w r f
  have pw : parse w.input = .write a data := by
    unfold w
    rw [request_input, parse, decode_encode]; rfl
  have vw : Valid sectors s w := by
    refine ⟨⟨rfl, Nat.zero_lt_succ 0, show 1 < U32_MOD by decide⟩, ?_⟩
    rw [pw]
    exact ⟨trivial, rfl, fit⟩
  obtain ⟨t, mw, nw, ew, hw⟩ := serves_ok sectors s w (request_nodup ..) vw ho
  have nw1 : nw = 1 := hw.spec.2.2.1
  subst nw
  have bw := hw.spec.2.2.2.1
  rw [pw, Payload] at bw
  obtain ⟨_, _, stable, mode, health⟩ := hw.write pw
  rw [hf, ite_eq_left rfl] at stable
  have pr : parse r.input = .read a := by
    unfold r
    rw [request_input, parse, decode_encode]; rfl
  have vr : Valid sectors t r := by
    refine ⟨⟨rfl, Nat.zero_lt_succ _, hu⟩, ?_⟩
    rw [pr]
    exact ⟨trivial, Nat.zero_lt_succ _, fit⟩
  obtain ⟨v, mr, nr, er, hr⟩ := serves_ok sectors t r (request_nodup ..) vr (health.trans ho)
  obtain ⟨br, rfl, hvt⟩ := hw.write_read pw hr pr rfl
  subst v
  have pf : parse f.input = .flush := by
    unfold f
    rw [request_input, parse, decode_encode]; rfl
  have vf : Valid sectors t f := by
    refine ⟨⟨rfl, Nat.zero_lt_succ 0, show 1 < U32_MOD by decide⟩, ?_⟩
    rw [pf]
    exact ⟨mode.trans hf, rfl⟩
  obtain ⟨u, mf, nf, ef, hfl⟩ := serves_ok sectors t f (request_nodup ..) vf (health.trans ho)
  have nf1 : nf = 1 := hfl.spec.2.2.1
  subst nf
  have bf := hfl.flush_status pf
  exact ⟨t, u, mw, mr, mf, ew, bw, stable, er, br, ef, bf, hw.write_flush_crash pw hfl pf⟩

set_option maxRecDepth 4096 in
/-- A reachable WRITE returns OK and changes byte zero. Power loss
before FLUSH restores the previous byte. The counterexample includes
the observed status, so a failed write cannot witness data loss. -/
theorem cached_loss_possible (sectors : UInt64) (pos : 0 < sectors.toNat) :
    let w := request 1 0 Example.body 1
    ∃ s t m, ProtocolReachable (model sectors) s ∧ Valid sectors s w ∧
      (model sectors).poll s w = some (.completed t m 1) ∧ w.observed m 1 = [0] ∧
      HostStep t (crash t) ∧ ProtocolReachable (model sectors) (crash t) ∧
      s.live 0 = 0 ∧ t.live 0 = 0x5a ∧ (crash t).live 0 = s.live 0 := by
  intro w
  have valid := Example.write_valid sectors pos
  have run := run_success sectors Example.start _ valid rfl
  rw [request_input, parse, decode_encode] at run
  refine ⟨Example.start, Example.dirty, writeConsumerStream w.mem w.writable [0],
    Example.start_reachable sectors, valid, congrArg some run, ?_, .powerLoss _,
    .host (Example.dirty_reachable sectors pos) (.powerLoss _), rfl, rfl, rfl⟩
  exact w.observe_commit [0] 1 (request_nodup ..) ⟨rfl, Nat.le_refl _, by decide⟩

end LeanVirtio.Device.Block
end
