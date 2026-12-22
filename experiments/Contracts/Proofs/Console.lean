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

public import Contracts.Spec.Console
public import Contracts.Proofs.Framework
public import LeanVirtio.Proofs.Device.Console.Runtime

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

theorem consoleCtlStep_iff (s : ConsoleState) (msg : ConsoleControlMsg) (s' : ConsoleState) :
    applyConsoleDriverControl s msg = some s' ↔ ConsoleCtlStep s msg s' := by
  cases msg with
  | deviceReady ok =>
    cases hm : s.multiport <;> simp [applyConsoleDriverControl, ConsoleCtlStep, hm, eq_comm]
  | portReady pid ok =>
    cases hm : s.multiport <;> cases hd : s.driverDeviceReady <;>
      simp [applyConsoleDriverControl, ConsoleCtlStep, hm, hd]
    cases h : lookupConsolePort s.ports pid.toNat <;> simp
    exact eq_comm
  | portOpen pid opened =>
    cases hm : s.multiport <;> cases hd : s.driverDeviceReady <;>
      simp [applyConsoleDriverControl, ConsoleCtlStep, hm, hd]
    cases h : lookupConsolePort s.ports pid.toNat with
    | none => simp
    | some p =>
      cases hp : p.driverReady <;> simp [hp]
      exact eq_comm
  | _ => simp [applyConsoleDriverControl, ConsoleCtlStep]

theorem consoleCtlCheck_iff (s : ConsoleState) (bs : List UInt8) :
    consoleCtlCheck s bs = true ↔ ConsoleCtlValid s bs := by
  cases h : decodeConsoleControlMsg? bs <;>
    simp [consoleCtlCheck, ConsoleCtlValid, h, ← consoleCtlStep_iff, Option.isSome_iff_exists]

/-- Check the public queue bound independently of the shared executable
predicate used by the strict request and handler checks. -/
theorem console_queue_bound (multi : Bool) (ports q : Nat) :
    consoleQueueValid multi ports q = true ↔
      if multi then 0 < ports ∧ q < 2 * ports + 2 else q < 2 := by
  cases multi
  · exact decide_eq_true_iff
  · simp only [consoleQueueValid, consoleNumQueues, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem console_request_iff (s : ConsoleState) (r : ChainRequest) :
    consoleCheckRequest s r = true ↔ consoleDriverValid s r := by
  unfold consoleCheckRequest consoleDriverValid
  cases consoleQueueRole r.qIdx <;>
    simp only [Bool.and_eq_true, consoleReceiveqRequestCheck_iff,
      consoleTransmitqRequestCheck_iff, consoleCtlCheck_iff]

theorem console_response_iff (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) :
    consoleCheckReply s r bs n = true ↔ consoleReply s r bs n := by
  unfold consoleCheckReply consoleReply
  cases consoleQueueRole r.qIdx <;>
    simp only [Bool.and_eq_true, consoleReceiveqResponseCheck_iff, beq_iff_eq, List.isEmpty_iff]

/-- The queue, direction and command checks belong to the driver. Only the
size of the pending control message is left to the readiness hypothesis. -/
theorem console_noFault (s : ConsoleState) (r : ChainRequest) (why : DeviceFaultReason)
    (hv : consoleDriverValid s r) (hr : consoleReady s r) : ¬ consoleFault s r why := by
  obtain ⟨hq, hv⟩ := hv
  unfold consoleFault
  rw [ite_eq_left hq]
  cases role : consoleQueueRole r.qIdx <;> rw [role] at hv
  case receiveq =>
    have hd : r.readable = [] := hv.no_readable
    have hn : r.capacity ≠ 0 := Nat.ne_of_gt hv.has_writable_cap
    simp [hd, hn]
  case transmitq =>
    have hd : r.writable = [] := hv.no_writable
    simp [hd]
  case controlRx =>
    have hd : r.readable = [] := hv.no_readable
    have hn : r.capacity ≠ 0 := Nat.ne_of_gt hv.has_writable_cap
    simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte, hn]
    rintro ⟨_, bs, rest, he, bad⟩
    obtain ⟨hle, hlt⟩ := hr role bs rest he
    rcases bad with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact Nat.not_lt_of_ge hle h
    · exact Nat.not_le_of_gt hlt h
  case controlTx =>
    have hd : r.writable = [] := hv.1.no_writable
    obtain ⟨msg, t, he, hs⟩ := hv.2
    simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
    rintro ⟨_, ⟨none, _⟩ | ⟨⟨m, hm, bad⟩, _⟩⟩
    · rw [he] at none
      contradiction
    · have eq := Option.some.inj (hm.symm.trans he)
      exact bad ⟨t, eq.symm ▸ hs⟩

/-- Compatibility quantifies over every allowed response, including short
data prefixes which this deterministic reference device would not select. -/
theorem console_compatible (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat)
    (hd : (flatRanges r.writable).Nodup) (hb : consoleReply s r bs n) :
    consoleAccepts r bs n := by
  obtain ⟨bounds, role⟩ := hb
  refine ⟨?_, bounds.exact_used_len, ?_⟩
  · exact r.observe_commit bs n hd ⟨bounds.exact_used_len, bounds.within_writable, bounds.fits_u32⟩
  · rw [bounds.exact_used_len]
    cases h : consoleQueueRole r.qIdx <;> rw [h] at role
    case receiveq | controlRx => exact bounds.within_writable
    case transmitq | controlTx => simp [role]

private theorem rx_valid (r : ChainRequest) (rd : r.readable = []) (hz : r.capacity ≠ 0) :
    ConsoleReceiveqRequestValid .oasisStrict r.readable r.writable :=
  ⟨rd, Nat.pos_of_ne_zero hz⟩

private theorem tx_valid (r : ChainRequest) (wr : r.writable = []) :
    ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable := ⟨wr⟩

private theorem empty_reply (r : ChainRequest) :
    ConsoleReceiveqResponseValid r.writable [] 0 :=
  ⟨Nat.zero_le _, by decide, rfl⟩

private theorem take_length_take (bs : List UInt8) (k : Nat) :
    bs.take (bs.take k).length = bs.take k := by
  by_cases hk : k ≤ bs.length
  · rw [List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), List.take_length]

private theorem drop_length_take (bs : List UInt8) (k : Nat) :
    bs.drop (bs.take k).length = bs.drop k := by
  by_cases hk : k ≤ bs.length
  · rw [List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), List.drop_length,
        List.drop_eq_nil_of_le (Nat.le_of_not_ge hk)]

private theorem rx_bound (r : ChainRequest) (pool : List UInt8) :
    let bs := pool.take (min r.capacity (U32_MOD - 1))
    ConsoleReceiveqResponseValid r.writable bs bs.length := by
  intro bs
  refine ⟨?_, ?_, rfl⟩
  · change bs.length ≤ r.capacity
    simp only [bs, List.length_take]
    omega
  · simp only [bs, U32_MOD, List.length_take]
    omega

private theorem data_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (pid : Nat)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .receiveq pid) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases rd : r.readable = []
  · by_cases hz : r.capacity = 0
    · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
        rd, hz, ConsoleResult, consoleFault]
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hz,
      Bool.false_and]
    have hv : consoleDriverValid s r := ⟨hq, by rw [role]; exact rx_valid r rd hz⟩
    have ready : consoleReady s r := by simp [consoleReady, role]
    cases hp : lookupConsolePort s.ports pid with
    | none =>
      exact ⟨hv, ready, ⟨empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, consoleIdle]⟩
    | some p =>
      dsimp only
      cases ho : (p.driverReady && p.hostOpen) with
      | false =>
        exact ⟨hv, ready, ⟨empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, ho, consoleIdle]⟩
      | true =>
        refine ⟨hv, ready, ⟨rx_bound r p.rxPending, ?_⟩, ?_⟩
        · simp only [role, consoleRxSource, hp, ho, ↓reduceIte]
          exact (take_length_take _ _).symm
        · simp only [consoleNext, role, hp, ho, ↓reduceIte, drop_length_take]
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, ConsoleResult, consoleFault]

private theorem data_tx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (pid : Nat)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .transmitq pid) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases wr : r.writable = []
  · have hv : consoleDriverValid s r := ⟨hq, by rw [role]; exact tx_valid r wr⟩
    have ready : consoleReady s r := by simp [consoleReady, role]
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hp : lookupConsolePort s.ports pid with
    | none =>
      exact ⟨hv, ready, ⟨empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, consoleIdle]⟩
    | some p =>
      dsimp only
      cases ho : (p.driverReady && p.guestOpen) <;>
        exact ⟨hv, ready, ⟨empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, ho, consoleIdle]⟩
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, ConsoleResult, consoleFault]

private theorem control_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .controlRx) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases rd : r.readable = []
  · by_cases hz : r.capacity = 0
    · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
        rd, hz, ConsoleResult, consoleFault]
    have hv : consoleDriverValid s r := ⟨hq, by rw [role]; exact rx_valid r rd hz⟩
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hz,
      Bool.false_and]
    cases hp : s.pendingControlRx with
    | nil =>
      exact ⟨hv, by simp [consoleReady, hp], ⟨empty_reply r, by simp [role, hp]⟩,
        by simp [consoleNext, role, hp]⟩
    | cons bs rest =>
      dsimp only
      split
      · rename_i hgt
        refine ⟨rfl, ?_⟩
        simp only [consoleFault, hq, role, rd, ne_eq, not_true_eq_false, hz, ↓reduceIte]
        exact ⟨trivial, bs, rest, hp, Or.inl ⟨hgt, trivial⟩⟩
      · rename_i hle
        split
        · rename_i hover
          refine ⟨rfl, ?_⟩
          simp only [consoleFault, hq, role, rd, ne_eq, not_true_eq_false, hz, ↓reduceIte]
          exact ⟨trivial, bs, rest, hp, Or.inr ⟨Nat.le_of_not_gt hle, hover, rfl⟩⟩
        · rename_i hlen
          have hw := Nat.le_of_not_gt hle
          have hu := Nat.lt_of_not_ge hlen
          refine ⟨hv, ?_, ⟨⟨hw, hu, rfl⟩, ?_⟩, ?_⟩
          · intro _ b tail ht
            rw [hp] at ht
            cases ht
            exact ⟨hw, hu⟩
          · simp [role, hp]
          · simp [consoleNext, role, hp]
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, ConsoleResult, consoleFault]

private theorem control_tx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .controlTx) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases wr : r.writable = []
  · simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeConsoleControlMsg? r.input with
    | none => simp [ConsoleResult, consoleFault, hq, role, wr, hd]
    | some msg =>
      dsimp only
      cases hc : applyConsoleDriverControl s msg with
      | none =>
        simp [ConsoleResult, consoleFault, hq, role, wr, hd, ← consoleCtlStep_iff, hc]
      | some u =>
        have step := (consoleCtlStep_iff s msg u).mp hc
        refine ⟨⟨hq, ?_⟩, by simp [consoleReady, role], ⟨empty_reply r, by simp [role]⟩, ?_⟩
        · rw [role]
          exact ⟨tx_valid r wr, msg, u, hd, step⟩
        · simp only [consoleNext, role]
          exact ⟨msg, u, hd, step, rfl⟩
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, ConsoleResult, consoleFault]

theorem console_handler_sound (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) : ConsoleResult s r (consoleHandle cfg s r) := by
  cases hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx with
  | false => simp [consoleHandle, handleConsoleChain, ConsoleResult, consoleFault, hq]
  | true =>
    cases role : consoleQueueRole r.qIdx with
    | receiveq pid => exact data_rx cfg strict s r pid hq role
    | transmitq pid => exact data_tx cfg strict s r pid hq role
    | controlRx => exact control_rx cfg strict s r hq role
    | controlTx => exact control_tx cfg strict s r hq role

/-- The checked executor never synthesizes an additional capacity or
overflow failure on a logical completion. -/
theorem console_refines (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) :
    (consoleContract cfg).Allowed s r (r.run (consoleProtocol cfg) s) := by
  have hs := console_handler_sound cfg strict s r
  unfold ChainRequest.run execDeviceProtocolChain
  cases he : consoleHandle cfg s r with
  | fault t why =>
    rw [he] at hs
    change (consoleProtocol cfg).handleChain s r.qIdx (readByteStream r.mem r.readable)
      (!r.readable.isEmpty) (!r.writable.isEmpty) (totalRangeBytes r.writable) = .fault t why at he
    simp only [he]
    exact ⟨hs, rfl⟩
  | complete t bs =>
    rw [he] at hs
    obtain ⟨hv, hr, hb, hn⟩ := hs
    have hw := hb.1.within_writable
    have hu := hb.1.fits_u32
    change (consoleProtocol cfg).handleChain s r.qIdx (readByteStream r.mem r.readable)
      (!r.readable.isEmpty) (!r.writable.isEmpty) (totalRangeBytes r.writable) = .complete t bs at he
    simp only [he, Nat.not_lt.mpr hw, Nat.not_le.mpr hu, ↓reduceIte]
    exact ⟨bs, hb, ⟨hv, hr, hn⟩, ⟨rfl, hw, hu⟩, rfl⟩

/-- Replacing a port with a new value for that ID leaves the ID list intact. -/
private theorem consoleUpdatedIds (ps : List ConsolePortState) (p : ConsolePortState) :
    (updateConsolePort ps p).map ConsolePortState.portId = ps.map ConsolePortState.portId := by
  unfold updateConsolePort
  rw [List.map_map]
  apply List.map_congr_left
  intro cur _
  dsimp only [Function.comp_apply]
  split
  · rename_i h
    exact (eq_of_beq h).symm
  · rfl

private theorem inv_of_console_ids {s t : ConsoleState} (hi : ConsolePortLifecycleInv s)
    (hm : t.maxNrPorts = s.maxNrPorts)
    (hids : t.ports.map ConsolePortState.portId = s.ports.map ConsolePortState.portId) :
    ConsolePortLifecycleInv t := by
  constructor
  · intro p hp
    have hx : p.portId ∈ t.ports.map ConsolePortState.portId := List.mem_map_of_mem hp
    rw [hids] at hx
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hx
    rw [hm, ← heq]
    exact hi.ports_in_bounds q hq
  · rw [hids]
    exact hi.ports_unique

/-- Closure for every allowed outcome, including allowed partial reads. -/
theorem console_preserves (cfg : ConsoleConfig) (s : ConsoleState) (r : ChainRequest)
    (out : DeviceExecOutcome ConsoleState) (hi : ConsolePortLifecycleInv s)
    (ha : (consoleContract cfg).Allowed s r out) : ConsolePortLifecycleInv (chainState out) := by
  cases out with
  | faulted t _ _ =>
    change ConsolePortLifecycleInv t
    rw [show t = s from ha.1.1]
    exact hi
  | completed t _ n =>
    obtain ⟨bs, _, ⟨_, _, hn⟩, _, _⟩ := ha
    change consoleNext s r bs n t at hn
    change ConsolePortLifecycleInv t
    unfold consoleNext at hn
    cases hrole : consoleQueueRole r.qIdx with
    | controlTx =>
      rw [hrole] at hn
      obtain ⟨msg, u, _, hs, rfl⟩ := hn
      have hu := T_console_apply_driver_preserves_portLifecycleInv s u msg hi
        ((consoleCtlStep_iff s msg u).mpr hs)
      exact inv_of_console_ids hu rfl rfl
    | controlRx =>
      simp only [hrole] at hn
      subst t
      exact inv_of_console_ids hi rfl rfl
    | receiveq pid | transmitq pid =>
      simp only [hrole] at hn
      split at hn
      · subst t
        exact inv_of_console_ids hi rfl rfl
      · split at hn
        · subst t
          exact inv_of_console_ids hi rfl (consoleUpdatedIds _ _)
        · subst t
          exact inv_of_console_ids hi rfl rfl

/-- Auxiliary events include host control emission, RX data injection, resize,
and pre-initialization emergency writes. -/
theorem console_aux_preserves (s t : ConsoleState) (hi : ConsolePortLifecycleInv s)
    (h : ConsoleAux s t) : ConsolePortLifecycleInv t := by
  cases h with
  | emit msg he => exact T_console_emit_preserves_portLifecycleInv s t msg hi he
  | inject pid bs he =>
    unfold enqueueConsoleRxBytes? at he
    split at he
    · cases he
    · cases he
      exact inv_of_console_ids hi rfl (consoleUpdatedIds _ _)
  | resize cols rows he =>
    unfold resizeConsoleSinglePort at he
    split at he
    · cases he
    · split at he
      · cases he
      · cases he
        exact inv_of_console_ids hi rfl (consoleUpdatedIds _ _)
  | emergency v => exact inv_of_console_ids hi rfl rfl

private theorem pending_emit {s t : ConsoleState} (msg : ConsoleControlMsg) (hi : PendingDecodable s)
    (he : emitConsoleDeviceControl s msg = some t) : PendingDecodable t := by
  unfold emitConsoleDeviceControl at he
  cases hc : consoleDeviceControlEmitCheck s msg with
  | false => simp [hc] at he
  | true =>
    have hv := (consoleDeviceControlEmitCheck_iff s msg).mp hc
    have dec := T_console_control_msg_roundtrip msg (by
      intro pid bs heq
      subst msg
      exact hv.2.2.2)
    have hq : t.pendingControlRx = s.pendingControlRx ++ [encodeConsoleControlMsg msg] := by
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
      cases msg <;> cases he <;> rfl
    intro bs hbs
    rw [hq, List.mem_append, List.mem_singleton] at hbs
    rcases hbs with old | rfl
    · exact hi _ old
    · exact ⟨msg, dec⟩

private theorem pending_host {s t : ConsoleState} (hi : PendingDecodable s) (h : ConsoleAux s t) :
    PendingDecodable t := by
  cases h with
  | emit msg he => exact pending_emit msg hi he
  | inject pid bs he =>
    unfold enqueueConsoleRxBytes? at he
    split at he <;> cases he
    exact hi
  | resize cols rows he =>
    unfold resizeConsoleSinglePort at he
    split at he
    · cases he
    · split at he <;> cases he
      exact hi
  | emergency v => exact hi

private theorem pending_next {s t : ConsoleState} {r : ChainRequest} {bs : List UInt8} {n : Nat}
    (hi : PendingDecodable s) (h : consoleNext s r bs n t) : PendingDecodable t := by
  unfold consoleNext at h
  cases hr : consoleQueueRole r.qIdx <;> simp only [hr] at h
  case receiveq | transmitq =>
    split at h
    · subst t
      exact hi
    · split at h <;> subst t <;> exact hi
  case controlRx =>
    subst t
    intro frame hf
    exact hi frame (List.mem_of_mem_drop hf)
  case controlTx =>
    obtain ⟨msg, u, _, hc, rfl⟩ := h
    cases msg <;> simp only [ConsoleCtlStep] at hc
    case deviceReady => obtain ⟨_, rfl⟩ := hc; exact hi
    case portReady => obtain ⟨_, _, _, _, rfl⟩ := hc; exact hi
    case portOpen => obtain ⟨_, _, _, _, _, rfl⟩ := hc; exact hi
    all_goals contradiction

theorem console_pending (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict) {s : ConsoleState}
    (h : ProtocolReachable (consoleModel cfg) s) : PendingDecodable s := by
  induction h with
  | init | reset | lock => exact fun _ hf => False.elim (List.not_mem_nil hf)
  | queueReset _ _ ih => exact ih
  | host _ ha ih => exact pending_host ih ha
  | @step s _ r ih =>
    have ha := console_refines cfg strict s r
    change PendingDecodable (chainState (r.run (consoleProtocol cfg) s))
    cases he : r.run (consoleProtocol cfg) s with
    | completed t _ n =>
      rw [he] at ha
      obtain ⟨bs, _, ⟨_, _, hn⟩, _, _⟩ := ha
      exact pending_next (r := r) (bs := bs) (n := n) ih hn
    | faulted t _ _ =>
      rw [he] at ha
      change PendingDecodable t
      rw [show t = s from ha.1.1]
      exact ih

/-- Delivery follows from the allowed response and postcondition for any
implementation. Only decodability of the pending queue needs a state invariant. -/
theorem console_control_rx_allowed (cfg : ConsoleConfig) {s t : ConsoleState}
    (hs : PendingDecodable s) (r : ChainRequest)
    (hr : consoleQueueRole r.qIdx = .controlRx) (hd : (flatRanges r.writable).Nodup)
    {frame : List UInt8} {rest : List (List UInt8)} (hp : s.pendingControlRx = frame :: rest)
    {mem' : ByteMem} {n : Nat}
    (ha : (consoleContract cfg).Allowed s r (.completed t mem' n)) :
    let observed := r.observed mem' n
    observed = frame ∧ n = frame.length ∧ t.pendingControlRx = rest ∧
      ∃ msg, decodeConsoleControlMsg? observed = some msg := by
  obtain ⟨hb, _, _, hn⟩ := DeviceContract.observed hd ha
  change consoleReply s r (r.observed mem' n) n at hb
  have head := hb.2
  simp only [hr, hp, List.headD] at head
  change consoleNext s r (r.observed mem' n) n t at hn
  simp only [consoleNext, hr, hp, List.drop_succ_cons, List.drop_zero] at hn
  refine ⟨head, hb.1.exact_used_len.trans (congrArg List.length head), by rw [hn], ?_⟩
  rw [head]
  exact hs frame (by simp [hp])

/-- A completed control RX with a pending frame delivers the exact next
message to the guest and removes just that frame. -/
theorem console_control_rx_delivery (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    {s t : ConsoleState} (hs : ProtocolReachable (consoleModel cfg) s) (r : ChainRequest)
    (hr : consoleQueueRole r.qIdx = .controlRx) (hd : (flatRanges r.writable).Nodup)
    {frame : List UInt8} {rest : List (List UInt8)} (hp : s.pendingControlRx = frame :: rest)
    {mem' : ByteMem} {n : Nat} (he : r.run (consoleProtocol cfg) s = .completed t mem' n) :
    let observed := (readByteStream mem' r.writable).take n
    observed = frame ∧ n = frame.length ∧ t.pendingControlRx = rest ∧
      ∃ msg, decodeConsoleControlMsg? observed = some msg := by
  have ha := console_refines cfg strict s r
  rw [he] at ha
  exact console_control_rx_allowed cfg (console_pending cfg strict hs) r hr hd hp ha

end LeanVirtio.Device

end
