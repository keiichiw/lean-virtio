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
public import LeanVirtio.Spec.Device.Console.Runtime

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace LeanVirtio.Device
open LeanVirtio LeanVirtio.Transport

/-! The standard device actions, host operations, and the dedicated
emergency-write entry point may be interleaved in any order. -/

inductive ConsoleMixedAction (Action : Type) where
  | device (a : Action)
  | host (a : ConsoleHostAction)
  | emergWrite (offset width : Nat) (value : UInt32)
  deriving Repr, DecidableEq

inductive ConsoleMixedOutcome (Outcome : Type) where
  | device (out : Outcome)
  | host (out : ConsoleHostActionOutcome)
  | emergWrite (out : ConsoleEmergWriteOutcome)
  deriving Repr, DecidableEq

def stepConsolePciMixed (c : ConsoleConfig) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (s : ConsolePciState) : ConsoleMixedAction PciDeviceAction →
      ConsolePciState × ConsoleMixedOutcome PciDeviceStepResult
  | .device a =>
    let (d, out) := stepConsolePci c cfg pol s a
    (d, .device out)
  | .host a =>
    let (d, out) := stepConsolePciHost cfg s a
    (d, .host out)
  | .emergWrite off width val =>
    let (d, out) := stepConsolePciEmergWrite cfg s off width val
    (d, .emergWrite out)

def runConsolePciMixed (c : ConsoleConfig) (cfg : PciDeviceConfig) (pol : QueuePolicy) :=
  runDeviceActions (stepConsolePciMixed c cfg pol)

def stepConsoleMmioMixed (c : ConsoleConfig) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (s : ConsoleMmioState) : ConsoleMixedAction MmioDeviceAction →
      ConsoleMmioState × ConsoleMixedOutcome MmioDeviceStepResult
  | .device a =>
    let (d, out) := stepConsoleMmio c cfg pol s a
    (d, .device out)
  | .host a =>
    let (d, out) := stepConsoleMmioHost cfg s a
    (d, .host out)
  | .emergWrite off width val =>
    let (d, out) := stepConsoleMmioEmergWrite cfg s off width val
    (d, .emergWrite out)

def runConsoleMmioMixed (c : ConsoleConfig) (cfg : MmioDeviceConfig) (pol : QueuePolicy) :=
  runDeviceActions (stepConsoleMmioMixed c cfg pol)

end LeanVirtio.Device

end
