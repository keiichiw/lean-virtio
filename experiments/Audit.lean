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

import Lean
import Contracts
import Contracts.Tests.Block
import Contracts.Tests.Console
import Contracts.Tests.Net

open Lean LeanVirtio.Device

/- Fail if a certificate disappears, even if its module was removed from
the umbrella. Also check every declaration in the imported contract modules,
so adding a proof or a regression does not require updating an allowlist. -/
run_cmd do
  let required := #[``entropy_certified, ``console_certified, ``Block.block_certified,
    ``Net.net_certified, ``console_mmio_all_roles, ``Block.block_mmio_roundtrip,
    ``Net.net_mmio_roundtrip, ``Net.net_mmio_packed_wait]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  let mut missing := required
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Contracts).isPrefixOf mod do continue
    for decl in data.constants do
      if let .thmInfo _ := decl then
        missing := missing.erase decl.name
        thms := thms + 1
      for ax in ← collectAxioms decl.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl.name} depends on unexpected axiom {ax}"
      checked := checked + 1
  unless missing.isEmpty do
    throwError "Missing contract theorems: {missing}"
  logInfo m!"Audited {checked} contract declarations including {thms} theorems."
