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

public import Contracts.Proofs.Console.Certificate
public import Contracts.Spec.ConsoleRuntime

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-! Host calls can change port records and the config space, but they cannot
renegotiate multiport. The existing host theorems establish queue and port
safety. We add config length and feature agreement by relating each successful
resize to an ordinary device-side config update. -/

private theorem mixed_emit_mode {s d : ConsoleState} {msg : ConsoleControlMsg}
    (h : emitConsoleDeviceControl s msg = some d) : d.multiport = s.multiport := by
  cases msg <;> unfold emitConsoleDeviceControl at h <;>
    repeat (first | contradiction | (cases h; rfl) | split at h)

private theorem mixed_enqueue_mode {s d : ConsoleState} {pid : Nat} {bs : List UInt8}
    (h : enqueueConsoleRxBytes? s pid bs = some d) : d.multiport = s.multiport := by
  unfold enqueueConsoleRxBytes? at h
  split at h <;> cases h
  rfl

private theorem mixed_resize_mode {s d : ConsoleState} {cols rows : UInt16}
    (h : resizeConsoleSinglePort s cols rows = some d) : d.multiport = s.multiport := by
  unfold resizeConsoleSinglePort at h
  repeat (first | contradiction | (cases h; rfl) | split at h)

/-- Host actions preserve the full console invariant, including pending config
space size and agreement with negotiated MULTIPORT. -/
theorem stepConsolePciHost_preserves_consoleInv
    (c : ConsoleConfig) (cfg : PciDeviceConfig) {s : ConsolePciState}
    (h : ConsolePciInv c cfg s) (a : ConsoleHostAction) :
    ConsolePciInv c cfg (stepConsolePciHost cfg s a).1 := by
  have hmode : (stepConsolePciHost cfg s a).1.devState.multiport = s.devState.multiport := by
    cases a <;> simp only [stepConsolePciHost]
    all_goals
      repeat' first
        | rfl
        | (apply mixed_emit_mode <;> assumption)
        | (apply mixed_resize_mode <;> assumption)
        | (apply mixed_enqueue_mode <;> assumption)
        | (split <;> try dsimp only)
  let viaStep := fun t => ∃ d : ConsolePciState,
    ConsolePciInv c cfg d ∧ d.bridged.transport = t ∧ d.devState = s.devState
  have same : viaStep s.bridged.transport := ⟨s, h, rfl, rfl⟩
  have update : ∀ {bs t}, stepPci cfg s.bridged.transport
      (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS bs) = .ok t → viaStep t := by
    intro bs t ok
    have size := h.2.2.1
    have nonempty : s.bridged.transport.configSpace.bytes.isEmpty = false := by
      cases eq : s.bridged.transport.configSpace.bytes with
      | nil => simp [CONSOLE_CONFIG_SPACE_SIZE, eq] at size
      | cons => rfl
    refine ⟨_, stepConsolePci_preserves_consoleInv c cfg .oasisStrict h
      (.transport (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS bs) none), ?_⟩
    simp only [stepConsolePci, stepPciDevice, stepPciBridged, consoleProtocol,
      consoleProfile, nonempty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ok]
    exact ⟨trivial, trivial⟩
  have via : viaStep (stepConsolePciHost cfg s a).1.bridged.transport := by
    cases a <;> simp only [stepConsolePciHost]
    all_goals repeat' first | exact same | (apply update <;> assumption) | (split <;> try dsimp only)
  obtain ⟨d, hd, ht, hs⟩ := via
  have base := stepConsolePciHost_preserves_inv c cfg h.1 h.2.1 a
  refine ⟨base.1, base.2.1, ?_⟩
  rw [← ht, hmode, ← hs]
  exact hd.2.2

/-- Host actions preserve the full console invariant, including pending config
space size and agreement with negotiated MULTIPORT. -/
theorem stepConsoleMmioHost_preserves_consoleInv
    (c : ConsoleConfig) (cfg : MmioDeviceConfig) {s : ConsoleMmioState}
    (h : ConsoleMmioInv c cfg s) (a : ConsoleHostAction) :
    ConsoleMmioInv c cfg (stepConsoleMmioHost cfg s a).1 := by
  have hmode : (stepConsoleMmioHost cfg s a).1.devState.multiport = s.devState.multiport := by
    cases a <;> simp only [stepConsoleMmioHost]
    all_goals
      repeat' first
        | rfl
        | (apply mixed_emit_mode <;> assumption)
        | (apply mixed_resize_mode <;> assumption)
        | (apply mixed_enqueue_mode <;> assumption)
        | (split <;> try dsimp only)
  let viaStep := fun t => ∃ d : ConsoleMmioState,
    ConsoleMmioInv c cfg d ∧ d.bridged.transport = t ∧ d.devState = s.devState
  have same : viaStep s.bridged.transport := ⟨s, h, rfl, rfl⟩
  have update : ∀ {bs t}, stepMmio cfg s.bridged.transport
      (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS bs) = .ok t → viaStep t := by
    intro bs t ok
    have size := h.2.2.1
    have nonempty : s.bridged.transport.configSpace.bytes.isEmpty = false := by
      cases eq : s.bridged.transport.configSpace.bytes with
      | nil => simp [CONSOLE_CONFIG_SPACE_SIZE, eq] at size
      | cons => rfl
    refine ⟨_, stepConsoleMmio_preserves_consoleInv c cfg .oasisStrict h
      (.transport (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS bs) none), ?_⟩
    simp only [stepConsoleMmio, stepMmioDevice, stepMmioBridged, consoleProtocol,
      consoleProfile, nonempty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ok]
    exact ⟨trivial, trivial⟩
  have via : viaStep (stepConsoleMmioHost cfg s a).1.bridged.transport := by
    cases a <;> simp only [stepConsoleMmioHost]
    all_goals repeat' first | exact same | (apply update <;> assumption) | (split <;> try dsimp only)
  obtain ⟨d, hd, ht, hs⟩ := via
  have base := stepConsoleMmioHost_preserves_inv c cfg h.1 h.2.1 a
  refine ⟨base.1, base.2.1, ?_⟩
  rw [← ht, hmode, ← hs]
  exact hd.2.2

theorem stepConsolePciMixed_preserves (c : ConsoleConfig) (cfg : PciDeviceConfig)
    (pol : QueuePolicy) (s : ConsolePciState) (a : ConsoleMixedAction PciDeviceAction)
    (h : ConsolePciInv c cfg s) : ConsolePciInv c cfg (stepConsolePciMixed c cfg pol s a).1 := by
  cases a with
  | device a => exact stepConsolePci_preserves_consoleInv c cfg pol h a
  | host a => exact stepConsolePciHost_preserves_consoleInv c cfg h a
  | emergWrite =>
    simp only [stepConsolePciMixed, stepConsolePciEmergWrite]
    repeat' first | exact h | exact ⟨h.1, ⟨h.2.1.1, h.2.1.2⟩, h.2.2⟩ | split

theorem console_pci_mixed_trace (c : ConsoleConfig) (cfg : PciDeviceConfig)
    (pol : QueuePolicy) (mem : ByteMem) (acts : List (ConsoleMixedAction PciDeviceAction))
    (hc : consoleProfile.pciConfigValid cfg = true) :
    ConsolePciInv c cfg (runConsolePciMixed c cfg pol (initConsolePciState c cfg mem) acts).1 :=
  runDeviceActions_preserves _ (ConsolePciInv c cfg)
    (stepConsolePciMixed_preserves c cfg pol) _ acts (initConsolePciState_consoleInv c cfg mem hc)

theorem stepConsoleMmioMixed_preserves (c : ConsoleConfig) (cfg : MmioDeviceConfig)
    (pol : QueuePolicy) (s : ConsoleMmioState) (a : ConsoleMixedAction MmioDeviceAction)
    (h : ConsoleMmioInv c cfg s) : ConsoleMmioInv c cfg (stepConsoleMmioMixed c cfg pol s a).1 := by
  cases a with
  | device a => exact stepConsoleMmio_preserves_consoleInv c cfg pol h a
  | host a => exact stepConsoleMmioHost_preserves_consoleInv c cfg h a
  | emergWrite =>
    simp only [stepConsoleMmioMixed, stepConsoleMmioEmergWrite]
    repeat' first | exact h | exact ⟨h.1, ⟨h.2.1.1, h.2.1.2⟩, h.2.2⟩ | split

theorem console_mmio_mixed_trace (c : ConsoleConfig) (cfg : MmioDeviceConfig)
    (pol : QueuePolicy) (mem : ByteMem) (acts : List (ConsoleMixedAction MmioDeviceAction))
    (hc : consoleProfile.mmioConfigValid cfg = true) :
    ConsoleMmioInv c cfg (runConsoleMmioMixed c cfg pol (initConsoleMmioState c cfg mem) acts).1 :=
  runDeviceActions_preserves _ (ConsoleMmioInv c cfg)
    (stepConsoleMmioMixed_preserves c cfg pol) _ acts (initConsoleMmioState_consoleInv c cfg mem hc)

namespace ProtocolReachable

variable {c : ConsoleConfig} {s t : ConsoleState}

private theorem emitAux (h : ProtocolReachable (consoleModel c) s)
    {msg : ConsoleControlMsg} (he : emitConsoleDeviceControl s msg = some t) :
    ProtocolReachable (consoleModel c) t :=
  .host h (ConsoleAux.emit msg he)

private theorem injectAux (h : ProtocolReachable (consoleModel c) s)
    {pid : Nat} {bs : List UInt8} (he : enqueueConsoleRxBytes? s pid bs = some t) :
    ProtocolReachable (consoleModel c) t :=
  .host h (ConsoleAux.inject pid bs he)

private theorem resizeAux (h : ProtocolReachable (consoleModel c) s)
    {cols rows : UInt16} (he : resizeConsoleSinglePort s cols rows = some t) :
    ProtocolReachable (consoleModel c) t :=
  .host h (ConsoleAux.resize cols rows he)

theorem consolePciStep (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (a : ConsoleMixedAction PciDeviceAction)
    (h : ProtocolReachable (consoleModel c) ds.devState) :
    ProtocolReachable (consoleModel c) (stepConsolePciMixed c cfg pol ds a).1.devState := by
  cases a with
  | device a =>
    have base (act : PciDeviceAction) :
        ProtocolReachable (consoleModel c)
          (stepPciDevice (consoleProtocol c) cfg pol ds act).1.devState :=
      pciStep cfg pol ds act h
    simp only [stepConsolePciMixed, stepConsolePci]
    repeat' first
      | exact h
      | exact base _
      | exact h.host (ConsoleAux.emergency _ _)
      | (split <;> try dsimp only)
  | host a =>
    cases a <;> simp only [stepConsolePciMixed, stepConsolePciHost]
    all_goals repeat' first
      | exact h
      | (apply emitAux h <;> assumption)
      | (apply resizeAux h <;> assumption)
      | (apply injectAux h <;> assumption)
      | (split <;> try dsimp only)
  | emergWrite =>
    simp only [stepConsolePciMixed, stepConsolePciEmergWrite]
    repeat' first | exact h | exact h.host (ConsoleAux.emergency _ _) | split

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem consoleMmioStep (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (a : ConsoleMixedAction MmioDeviceAction)
    (h : ProtocolReachable (consoleModel c) ds.devState) :
    ProtocolReachable (consoleModel c) (stepConsoleMmioMixed c cfg pol ds a).1.devState := by
  cases a with
  | device a =>
    have base (act : MmioDeviceAction) :
        ProtocolReachable (consoleModel c)
          (stepMmioDevice (consoleProtocol c) cfg pol ds act).1.devState :=
      mmioStep cfg pol ds act h
    simp only [stepConsoleMmioMixed, stepConsoleMmio]
    repeat' first
      | exact h
      | exact base _
      | exact h.host (ConsoleAux.emergency _ _)
      | (split <;> try dsimp only)
  | host a =>
    cases a <;> simp only [stepConsoleMmioMixed, stepConsoleMmioHost]
    all_goals repeat' first
      | exact h
      | (apply emitAux h <;> assumption)
      | (apply resizeAux h <;> assumption)
      | (apply injectAux h <;> assumption)
      | (split <;> try dsimp only)
  | emergWrite =>
    simp only [stepConsoleMmioMixed, stepConsoleMmioEmergWrite]
    repeat' first | exact h | exact h.host (ConsoleAux.emergency _ _) | split

end ProtocolReachable

theorem console_pci_certified (c : ConsoleConfig) (strict : c.policy = .oasisStrict)
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy) (mem : ByteMem) (hc : consolePciConfigValid c cfg = true) :
    RuntimeLaws (consoleContract c) (consoleModel c) (stepConsolePciMixed c cfg pol)
      PciDeviceState.devState (ConsolePciInv c cfg) (initConsolePciState c cfg mem) where
  device := by
    apply console_certified c strict
    simp only [consolePciConfigValid, Bool.and_eq_true] at hc
    exact (consoleConfigValid_iff c).mp hc.1.1.1
  init := by
    apply initConsolePciState_consoleInv
    simp only [consolePciConfigValid, Bool.and_eq_true] at hc
    exact hc.1.1.2
  project_init := rfl
  closed := stepConsolePciMixed_preserves c cfg pol
  project_step := ProtocolReachable.consolePciStep cfg pol

theorem console_mmio_certified (c : ConsoleConfig) (strict : c.policy = .oasisStrict)
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy) (mem : ByteMem) (hc : consoleMmioConfigValid c cfg = true) :
    RuntimeLaws (consoleContract c) (consoleModel c) (stepConsoleMmioMixed c cfg pol)
      MmioDeviceState.devState (ConsoleMmioInv c cfg) (initConsoleMmioState c cfg mem) where
  device := by
    apply console_certified c strict
    simp only [consoleMmioConfigValid, Bool.and_eq_true] at hc
    exact (consoleConfigValid_iff c).mp hc.1.1.1
  init := by
    apply initConsoleMmioState_consoleInv
    simp only [consoleMmioConfigValid, Bool.and_eq_true] at hc
    exact hc.1.1.2
  project_init := rfl
  closed := stepConsoleMmioMixed_preserves c cfg pol
  project_step := ProtocolReachable.consoleMmioStep cfg pol

/-- As a consequence, all pending control messages after any mixed trace
decode, including messages interleaved with guest and host events. -/
theorem console_pci_pending_trace (c : ConsoleConfig) (strict : c.policy = .oasisStrict)
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hc : consolePciConfigValid c cfg = true) (acts : List (ConsoleMixedAction PciDeviceAction)) :
    let ds := (runConsolePciMixed c cfg pol (initConsolePciState c cfg mem) acts).1
    ConsolePciInv c cfg ds ∧ PendingDecodable ds.devState := by
  have h := (console_pci_certified c strict cfg pol mem hc).trace acts
  exact ⟨h.1, console_pending c strict h.2.1⟩

/-- As a consequence, all pending control messages after any mixed trace
decode, including messages interleaved with guest and host events. -/
theorem console_mmio_pending_trace (c : ConsoleConfig) (strict : c.policy = .oasisStrict)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hc : consoleMmioConfigValid c cfg = true) (acts : List (ConsoleMixedAction MmioDeviceAction)) :
    let ds := (runConsoleMmioMixed c cfg pol (initConsoleMmioState c cfg mem) acts).1
    ConsoleMmioInv c cfg ds ∧ PendingDecodable ds.devState := by
  have h := (console_mmio_certified c strict cfg pol mem hc).trace acts
  exact ⟨h.1, console_pending c strict h.2.1⟩

end LeanVirtio.Device

end
