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

public import Contracts.Proofs.ConsoleRuntime
public import LeanVirtio.Proofs.Witnesses.Device.Console

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport Witnesses

/-- Before negotiation a device offering emergency writes accepts the
low byte. A non-register offset must leave the log unchanged. -/
theorem console_mixed_emergency :
    let cfg := mkConsoleMmioConfig witnessRam 8 false 1
      (featureBit VIRTIO_CONSOLE_F_EMERG_WRITE) 0
    let start := initConsoleMmioState {} cfg sentinelMem
    let (s, res) := stepConsoleMmioMixed {} cfg witnessPol start
      (.emergWrite CONSOLE_CFG_OFF_EMERG_WR 4 0x12340041)
    let (t, _) := stepConsoleMmioMixed {} cfg witnessPol s (.emergWrite 0 4 0x42)
    res = .emergWrite (.written 0x41) ∧ s.devState.emergLog = [0x41] ∧
      t.devState.emergLog = s.devState.emergLog ∧ t.bridged.transport.status = 0 := by
  decide

namespace ConsoleWalk

def config : ConsoleConfig := { multiport := true, maxNrPorts := 2 }
def mmio : MmioDeviceConfig := mkConsoleMmioConfig witnessRam 8 true 2

/-- Three control TX messages and a one-byte data TX payload are resident
before the first step. No intermediate state or memory is patched. -/
def mem : ByteMem := fun a =>
  let cmds := encodeConsoleControlMsg (.deviceReady true) ++
    encodeConsoleControlMsg (.portReady 1 true) ++ encodeConsoleControlMsg (.portOpen 1 true)
  if 0x100040000 ≤ a && a < 0x100040018 then cmds.getD (a - 0x100040000) 0
  else if a == 0x100070000 then 0x58 else 0xEE

def serve (s : ConsoleMmioState) (q : Nat) (avail : UInt16) (addr len flags : Nat) :=
  stepConsoleMmio config mmio witnessPol s
    (.queue (.serveSplit q avail 0 [(0, ⟨addr, len, flags, 0⟩)] [] 0 0))

def bytes (s : ConsoleMmioState) (addr len : Nat) :=
  readByteStream s.mem [⟨addr, len⟩]

def served (r : MmioDeviceStepResult) (n : Nat) : Bool :=
  match r with
  | .queueStep (.servedSplit e k _) => e.id == 0 && e.len.toNat == n && k == n
  | _ => false

/-- One bridged run, including multiport negotiation, both control directions,
host injection, and data RX and TX on port 1. -/
def allRoles : Bool :=
  let init := initConsoleMmioState config mmio mem
  let (s0, _) := runConsoleMmioTrace config mmio witnessPol init
    (consoleMmioInitActs (featureBit VIRTIO_CONSOLE_F_MULTIPORT) 1 [2, 3, 4, 5])
  let (s1, ready) := serve s0 3 1 0x100040000 8 0
  let (s2, add) := stepConsoleMmioHost mmio s1 (.emitControl (.deviceAdd 1))
  let (s3, added) := serve s2 2 1 0x100050000 8 VIRTQ_DESC_F_WRITE
  let (s4, portReady) := serve s3 3 2 0x100040008 8 0
  let (s5, opened) := stepConsoleMmioHost mmio s4 (.emitControl (.portOpen 1 true))
  let (s6, notice) := serve s5 2 2 0x100050008 8 VIRTQ_DESC_F_WRITE
  let (s7, portOpen) := serve s6 3 3 0x100040010 8 0
  let (s8, inject) := stepConsoleMmioHost mmio s7 (.enqueueRx 1 [0x41, 0x42])
  let (s9, rx) := serve s8 4 1 0x100060000 4 VIRTQ_DESC_F_WRITE
  let (s10, tx) := serve s9 5 1 0x100070000 1 0
  consoleMmioConfigValid config mmio && s0.devState.multiport &&
    served ready 0 && s1.devState.driverDeviceReady && add == .controlEmitted false &&
    served added 8 && bytes s3 0x100050000 8 == encodeConsoleControlMsg (.deviceAdd 1) &&
    served portReady 0 && opened == .controlEmitted false && served notice 8 &&
    bytes s6 0x100050008 8 == encodeConsoleControlMsg (.portOpen 1 true) &&
    served portOpen 0 && inject == .rxEnqueued && served rx 2 && served tx 0 &&
    bytes s10 0x100060000 4 == [0x41, 0x42, 0xEE, 0xEE] &&
    match lookupConsolePort s10.devState.ports 1 with
    | some p => p.hostOpen && p.guestOpen && p.driverReady && p.rxPending.isEmpty && p.txLog == [0x58]
    | none => false

end ConsoleWalk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem console_mmio_all_roles : ConsoleWalk.allRoles = true := by decide

end LeanVirtio.Device

namespace LeanVirtio.Device.Witnesses
open LeanVirtio LeanVirtio.Transport LeanVirtio.Device

/-- A single descriptor on a split queue. Head 0 is reused only after completion. -/
def mixedServe (q : Nat) (avail : UInt16) (addr len flags : Nat) :
    ConsoleMixedAction MmioDeviceAction :=
  .device (.queue (.serveSplit q avail 0 [(0, ⟨addr, len, flags, 0⟩)] [] 0 0))

def mixedConsoleConfig : ConsoleConfig := { multiport := true, maxNrPorts := 1 }

def mixedMmioConfig : MmioDeviceConfig :=
  mkConsoleMmioConfig witnessRam 8 true 1 (featureBit VIRTIO_CONSOLE_F_SIZE)

def mixedConsoleMem : ByteMem :=
  let bytes := encodeConsoleControlMsg (.deviceReady true) ++
    encodeConsoleControlMsg (.portReady 0 true) ++ encodeConsoleControlMsg (.portOpen 0 true)
  fun a =>
    if 0x100040000 ≤ a && a < 0x100040018 then bytes.getD (a - 0x100040000) 0
    else if a == 0x100070000 then 0x58 else 0xEE

def mixedConsoleActions : List (ConsoleMixedAction MmioDeviceAction) :=
  let bits := featureBit VIRTIO_CONSOLE_F_MULTIPORT ||| featureBit VIRTIO_CONSOLE_F_SIZE
  (consoleMmioInitActs bits 1 [0, 1, 2, 3]).map ConsoleMixedAction.device ++
  [ mixedServe 3 1 0x100040000 8 0  -- DEVICE_READY
  , .host (.emitControl (.deviceAdd 0))
  , mixedServe 2 1 0x100050000 16 VIRTQ_DESC_F_WRITE
  , mixedServe 3 2 0x100040008 8 0  -- PORT_READY
  , .host (.emitControl (.consolePort 0 true))
  , mixedServe 2 2 0x100050010 16 VIRTQ_DESC_F_WRITE
  , .host (.emitControl (.portOpen 0 true))
  , mixedServe 2 3 0x100050020 16 VIRTQ_DESC_F_WRITE
  , mixedServe 3 3 0x100040010 8 0  -- PORT_OPEN
  , .host (.emitControl (.resize 0 132 43))
  , mixedServe 2 4 0x100050030 16 VIRTQ_DESC_F_WRITE
  , .host (.enqueueRx 0 [0x41, 0x42])
  , mixedServe 0 1 0x100060000 4 VIRTQ_DESC_F_WRITE
  , mixedServe 1 1 0x100070000 1 0 ]

def mixedConsoleFinal : ConsoleMmioState :=
  (runConsoleMmioMixed mixedConsoleConfig mixedMmioConfig witnessPol
    (initConsoleMmioState mixedConsoleConfig mixedMmioConfig mixedConsoleMem)
    mixedConsoleActions).1

theorem mixed_console_invariant :
    ConsoleMmioInv mixedConsoleConfig mixedMmioConfig mixedConsoleFinal :=
  (console_mmio_pending_trace mixedConsoleConfig rfl mixedMmioConfig witnessPol
    mixedConsoleMem (by decide) mixedConsoleActions).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- All four roles complete in one trace starting at reset. No direct edits to
device state or guest memory occur after initialization. -/
theorem mixed_console_four_roles :
    let d := mixedConsoleFinal
    consoleMmioConfigValid mixedConsoleConfig mixedMmioConfig = true ∧
    d.devState.driverDeviceReady = true ∧
    d.devState.requestsServed = 9 ∧
    d.devState.pendingControlRx = [] ∧
    d.devState.pendingConsolePortOpen = [] ∧
    d.bridged.transport.configSpace.readLE? CONSOLE_CFG_OFF_COLS 2 = some 132 ∧
    d.bridged.transport.configSpace.readLE? CONSOLE_CFG_OFF_ROWS 2 = some 43 ∧
    readByteStream d.mem [⟨0x100050030, 12⟩] = encodeConsoleControlMsg (.resize 0 132 43) ∧
    readByteStream d.mem [⟨0x100060000, 4⟩] = [0x41, 0x42, 0xEE, 0xEE] ∧
    (lookupConsolePort d.devState.ports 0).map ConsolePortState.txLog = some [0x58] := by
  decide

end LeanVirtio.Device.Witnesses

end
