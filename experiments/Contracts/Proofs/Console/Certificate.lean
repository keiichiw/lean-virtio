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

public import Contracts.Proofs.Console

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

private def ConsoleSuccess (cfg : ConsoleConfig) (op : ConsoleOp cfg.multiport) : Prop :=
  (consoleContract cfg).HasWitness (consoleModel cfg) op

private def readyRequest : ChainRequest :=
  ⟨fun a => (encodeConsoleControlMsg (.deviceReady true)).getD a 0, 3, [⟨0, 8⟩], []⟩

/-- Negotiate VERSION_1 only so both device configurations expose open port 0.
We inject a byte even if the initial RX buffer is empty. -/
private theorem dataSuccess (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict) :
    ConsoleSuccess cfg .rx ∧ ConsoleSuccess cfg .tx := by
  let features := featureBit VIRTIO_F_VERSION_1
  let fallback := initConsoleState {cfg with multiport := false}
  have hr : ProtocolReachable (consoleModel cfg) fallback := by
    have lock := ProtocolReachable.lock (M := consoleModel cfg) .init features
    have hf : hasFeatureBit features VIRTIO_CONSOLE_F_MULTIPORT = false := by decide
    simp only [consoleModel, consoleProtocol, configureConsoleFeatures, hf, Bool.and_false] at lock
    exact lock
  cases cfg with
  | mk m n c r seed pol =>
    change pol = _ at strict
    subst pol
    let cfg : ConsoleConfig := ⟨m, n, c, r, seed, .oasisStrict⟩
    constructor
    · let rx : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0, 1⟩]⟩
      let injected := enqueueConsoleRxBytes fallback 0 [65]
      have hi : ProtocolReachable (consoleModel cfg) injected := by
        exact .host hr (ConsoleAux.inject 0 [65] rfl)
      cases seed <;>
        exact ⟨_, rx, _, _, 1, hi, trivial, ⟨rfl, rfl, by decide⟩,
          (by intro h; contradiction), by decide, rfl, by decide, rfl⟩
    · let tx : ChainRequest := ⟨fun _ => 88, 1, [⟨0, 1⟩], []⟩
      exact ⟨_, tx, _, _, 0, hr, trivial, ⟨rfl, ⟨rfl⟩⟩,
          (by intro h; contradiction), by decide, rfl, rfl, Nat.zero_lt_succ 0⟩

/-- Negotiate MULTIPORT, send DEVICE_READY, then deliver the host's
DEVICE_ADD response through control RX. -/
private theorem controlSuccess (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (enabled : cfg.multiport = true) (valid : ConsoleConfigValid cfg) :
    ConsoleSuccess cfg (.controlTx enabled) ∧ ConsoleSuccess cfg (.controlRx enabled) := by
  cases cfg with
  | mk m n c r seed pol =>
    change pol = _ at strict
    change m = true at enabled
    subst pol
    subst m
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt valid.1)
    let cfg : ConsoleConfig := ⟨true, n + 1, c, r, seed, .oasisStrict⟩
    let bits := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_CONSOLE_F_MULTIPORT
    let s := initConsoleState cfg
    have hs : ProtocolReachable (consoleModel cfg) s := by
      have lock := ProtocolReachable.lock (M := consoleModel cfg) .init bits
      have hf : hasFeatureBit bits VIRTIO_CONSOLE_F_MULTIPORT = true := by decide
      simp only [consoleModel, consoleProtocol, configureConsoleFeatures, hf, Bool.and_true] at lock
      exact lock
    constructor
    · exact ⟨s, readyRequest, _, _, 0, hs, trivial, ⟨rfl, ⟨rfl⟩, ⟨.deviceReady true, _, rfl, rfl, rfl⟩⟩,
        (by intro h; contradiction), by decide, rfl, rfl, rfl, rfl⟩
    · let ready := chainState (readyRequest.run (consoleModel cfg).protocol s)
      let announced := (emitConsoleDeviceControl ready (.deviceAdd 0)).getD ready
      have ha : ProtocolReachable (consoleModel cfg) announced :=
        .host (.step hs readyRequest) (ConsoleAux.emit (.deviceAdd 0) rfl)
      let read : ChainRequest := ⟨fun _ => 0, 2, [], [⟨0, 8⟩]⟩
      exact ⟨announced, read, _, _, 8, ha, trivial, ⟨rfl, rfl, by decide⟩,
        (by intro _ bs rest h; cases h; exact ⟨by decide, by decide⟩),
        by decide, rfl, by decide, rfl⟩

theorem console_witnesses (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (valid : ConsoleConfigValid cfg) :
    ∀ op : (consoleContract cfg).Op,
      (consoleContract cfg).HasWitness (consoleModel cfg) op := by
  change ∀ op : ConsoleOp cfg.multiport, ConsoleSuccess cfg op
  intro op
  cases op with
  | rx => exact (dataSuccess cfg strict).1
  | tx => exact (dataSuccess cfg strict).2
  | controlTx e => exact (controlSuccess cfg strict e valid).1
  | controlRx e => exact (controlSuccess cfg strict e valid).2

/-- One certificate covers all port numbers, all states satisfying the port
invariant and all requests, including the malformed and degenerate ones. -/
theorem console_certified (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (valid : ConsoleConfigValid cfg) : DeviceLaws (consoleContract cfg) (consoleModel cfg) where
  profile := rfl
  request_iff := console_request_iff
  response_iff := console_response_iff
  init := initConsoleState_portLifecycleInv cfg
  reset := fun _ => ⟨rfl, initConsoleState_portLifecycleInv cfg⟩
  queueReset := fun _ _ h => ⟨rfl, h⟩
  lock := by
    intro bits s _
    obtain ⟨hm, he, hi, hf⟩ := T_console_configureFeatures_sound cfg bits s
    exact ⟨⟨hm, he, hf⟩, hi⟩
  host := console_aux_preserves
  start_iff := fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  ready_start := fun _ _ _ _ _ => trivial
  idle := fun _ _ _ h => (h trivial).elim
  refines := fun s r _ _ => console_refines cfg strict s r
  preserves := console_preserves cfg
  noFault := fun s r w _ _ hv hr hf => console_noFault s r w hv hr hf.2
  compatible := fun s r bs n _ _ => console_compatible s r bs n
  nonempty := ⟨ConsoleOp.rx⟩
  witnesses := console_witnesses cfg strict valid

theorem console_default_certified : DeviceLaws (consoleContract {}) (consoleModel {}) :=
  console_certified {} rfl (by unfold ConsoleConfigValid; decide)

/-- Exact completion criterion. This is for the strict checking policy,
not a fairness guarantee or a claim that the port actually transfers data. -/
theorem console_completion_iff (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (valid : ConsoleConfigValid cfg) (s : ConsoleState) (r : ChainRequest)
    (hi : ConsolePortLifecycleInv s) :
    (∃ t m n, r.run (consoleProtocol cfg) s = .completed t m n) ↔
      consoleDriverValid s r ∧ consoleReady s r := by
  constructor
  · rintro ⟨t, m, n, he⟩
    have ha := console_refines cfg strict s r
    rw [he] at ha
    obtain ⟨_, _, ⟨hv, hr, _⟩, _⟩ := ha
    exact ⟨hv, hr⟩
  · rintro ⟨hv, hr⟩
    exact (console_certified cfg strict valid).progress s r hi hv hr

/-- Even a structurally valid buffer can be too short. Under AMB-CON-05 the
strict executor leaves the entire pending list, state and memory unchanged. -/
theorem console_short_control_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (hv : consoleDriverValid s r)
    (role : consoleQueueRole r.qIdx = .controlRx)
    {bs : List UInt8} {tail : List (List UInt8)} (head : s.pendingControlRx = bs :: tail)
    (small : r.capacity < bs.length) :
    ¬ consoleReady s r ∧
    r.run (consoleProtocol cfg) s = .faulted s r.mem (.invalidControlMessage 1) := by
  refine ⟨fun hr => Nat.not_le_of_gt small (hr role bs tail head).1, ?_⟩
  obtain ⟨hq, h⟩ := hv
  rw [role] at h
  have hd : r.readable = [] := h.no_readable
  have hz := Nat.ne_of_gt h.has_writable_cap
  unfold ChainRequest.capacity at small
  simp [ChainRequest.run, execDeviceProtocolChain, consoleProtocol, handleConsoleChain,
    strict, ConsolePolicy.oasisStrict, hq, role, hd, hz, head, small]

/-- A closed endpoint's zero completion alone cannot witness data TX. -/
theorem closed_tx_is_not_a_witness (s : ConsoleState) (m : Bool) :
    ¬ consoleEffect (ConsoleOp.tx (multi := m)) s (consoleIdle s) 0 := by
  simp [consoleEffect, consoleIdle]

/-- The wire contract allows a shorter prefix than the model chooses. -/
theorem console_accepts_partial :
    let s := initConsoleState { initialRxPort0 := [1, 2, 3] }
    let r : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0x1000, 3⟩]⟩
    consoleCheckReply s r [1] 1 = true ∧ consoleCheckReply s r [2] 1 = false ∧
    consoleAccepts r [1] 1 := by
  intro s r
  exact ⟨by decide, by decide,
    console_compatible s r _ _ (by decide) ((console_response_iff _ _ _ _).mp (by decide))⟩

end LeanVirtio.Device

end
