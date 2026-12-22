<!--
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-->

# Repository Layout & Module Architecture

`lean-virtio` separates the **trusted specification surface** (`LeanVirtio/Spec/`)
from its **machine-checked proofs and witnesses** (`LeanVirtio/Proofs/`), its
**OASIS specification ambiguity catalog** (`LeanVirtio/Ambiguities/`), its
**generic RC11 memory model** (`LeanVirtio/RC11/`), and its **executable oracle
and reflection tooling** (`LeanVirtio/Oracle/`, `LeanVirtio/Tools/`).

## Directory Tree

```text
lean-virtio/
├── README.md                     # Overview, quick start, links into docs/
├── CONTRIBUTING.md  LICENSE
├── lakefile.toml  lean-toolchain  lake-manifest.json
├── run_tests.py                  # Unified runner discovering tests/*/ and **/tests/
│
├── LeanVirtio.lean               # Full umbrella: Spec + Proofs + Ambiguities + RC11
├── LeanVirtio/
│   ├── Spec.lean                 # Spec-only umbrella (trusted spec surface)
│   ├── Spec/                     # ONLY definitions (+ minimal definitional instances / termination)
│   │   ├── Basic.lean            # Architectural constants, GPA ranges, RamLayout
│   │   ├── Features.lean         # §2.2 & §6 feature bits, TransportKind, VqFeatures
│   │   ├── Lifecycle/            # §2.1 status, §2.4 reset, §2.5 config, §2.9 notify, §3 init/suspend
│   │   │   ├── Status.lean
│   │   │   ├── StateMachine.lean
│   │   │   └── ConfigSpace.lean
│   │   ├── Virtqueue.lean        # Spec-only Virtqueue umbrella
│   │   ├── Virtqueue/            # §2.7 Split, §2.8 Packed, state machines, consumer, ordering
│   │   │   ├── Common.lean  Split.lean  Packed.lean
│   │   │   ├── StateMachine/{Queue,Driver,Device,ClosedLoop}.lean
│   │   │   ├── Consumer/{ByteStream,Contracts,WorkerTrace}.lean
│   │   │   └── Ordering/{Contract,Split,Packed}.lean
│   │   ├── Transport.lean        # Spec-only Lifecycle + Transport umbrella
│   │   ├── Transport/            # §4.1 PCI, §4.2 MMIO, queue slots & transport runtime
│   │   │   ├── QueueSlot.lean  Pci.lean  Mmio.lean  Runtime.lean
│   │   ├── Device.lean           # Spec-only Chapter 5 Device umbrella
│   │   └── Device/               # §5 devices, one directory per concrete device
│   │       ├── Framework.lean    # DeviceProtocol / DeviceProfile
│   │       ├── Runtime.lean      # Generic transport-bridged device runtime
│   │       ├── Interface.lean    # Shared VirtioDeviceSpec interface & generic PCI/MMIO steppers
│   │       ├── Console/{Protocol,Runtime}.lean
│   │       └── Entropy/{Protocol,Runtime}.lean
│   │
│   ├── Proofs.lean               # Proofs & witnesses umbrella
│   ├── Proofs/                   # Mirrors Spec/ 1:1
│   │   ├── Basic.lean
│   │   ├── Lifecycle.lean
│   │   ├── Virtqueue.lean
│   │   ├── Virtqueue/{Split,Packed,StateMachine,Consumer,Ordering}/
│   │   ├── Transport.lean
│   │   ├── Transport/{Pci,Mmio,Runtime}.lean
│   │   ├── Device.lean
│   │   ├── Device/{Framework,Runtime,Interface,Console/{Protocol,Runtime},Entropy/{Protocol,Runtime}}.lean
│   │   └── Witnesses/            # Constructive positive & negative non-vacuity witnesses
│   │       ├── Virtqueue.lean  VirtqueueStateMachine.lean  VirtqueueNegative.lean
│   │       ├── Transport.lean
│   │       └── Device/{Console,Entropy}.lean
│   │
│   ├── Ambiguities.lean          # Master index of all 26 OASIS ambiguities
│   ├── Ambiguities/              # Layer-scoped ambiguity modules (matching traceability/ledgers/*.toml)
│   │   ├── Virtqueue.lean        # AMB-01, 02, 03, 07, 13, 14
│   │   ├── Transport.lean        # AMB-15 .. AMB-22
│   │   ├── Console.lean          # AMB-CON-01 .. AMB-CON-06
│   │   └── Entropy.lean          # AMB-ENT-01 .. AMB-ENT-06
│   │
│   ├── RC11/                     # Generic RC11 weak-memory model + build-time #guard litmus verdicts
│   │   └── Basic.lean  Relations.lean  Consistency.lean  Litmus.lean  Robustness.lean
│   ├── Trace/Attr.lean           # Precompiled @[oasis] / @[oasis_condition] attribute (meta)
│   │
│   ├── Oracle/                   # Executable test oracle (mirrors Spec/ layers; not in LeanVirtio.lean)
│   │   ├── PROTOCOL.md           # Versioned oracle stdin/stdout line-protocol contract
│   │   ├── Main.lean
│   │   └── Virtqueue/  Transport/  Device/
│   └── Tools/                    # Lean reflection executable (not in LeanVirtio.lean)
│       └── TraceExport/
│
├── traceability/                 # OASIS ↔ Lean mapping: ledgers, extractor, checker, & tests
│   ├── README.md                 # Ledger schema, rules R1-R13, outputs
│   ├── ledgers/                  # virtqueue.toml, transport.toml, device_console.toml, device_entropy.toml
│   ├── oasis_tex.py              # third_party/virtio-spec -> build/sentences.json
│   ├── check_trace.py            # ledgers + sentences + trace_export -> build/trace.json
│   └── tests/
│
├── tests/                        # Pure tests of the Lean library (no standalone CLIs)
│   ├── oracle/                   # test_{vectors,transport,console,entropy}.py + vectors/*.json
│   └── reference/                # Independent Python reference evaluators/simulators & evaluator mutation
│
├── tools/                        # Standalone developer CLIs with co-located docs & tests/
│   ├── viewer/                   # build_site.py, template.html, README.md, DESIGN.md, tests/
│   ├── lint/                     # spec_structure.py (S1-S5), allowlist.toml, README.md, tests/
│   └── mutation/                 # transport.py, device.py, relaxation.py, README.md, tests/
│
├── conformance/                  # VIRTIO 1.4 conformance tooling
│   ├── README.md                 # Conformance overview; points to auditor/
│   └── auditor/
│       ├── README.md             # Offline Trace Auditor quickstart
│       ├── QEMU_GUIDE.md         # End-to-end QEMU instrumentation walkthrough
│       ├── recorder/             # C99 recorder (lv_trace_recorder.h), convert_log.py (LOG_CONVERTER.md), examples/, tests/
│       ├── audit/                # lv_audit.py, lv-trace-v1 schema, TRACE_FORMAT.md, examples/, tests/
│       └── explain/              # lv_explain.py, scorecard.py, SCORECARD_FORMAT.md, examples/, tests/
│
├── docs/                         # Cross-cutting docs only
│   ├── layout.md                 # This document
│   └── oasis-coverage.md         # OASIS section -> Lean module map
│
├── build/                        # Generated (gitignored): export.json, sentences.json, trace.json
├── dist/                         # Generated (gitignored): Spec Viewer index.html
└── third_party/virtio-spec/      # Pinned OASIS VIRTIO 1.4 CS01 LaTeX/C submodule
```

## Layering & Mirroring Rules

1. **Strict Acyclic Specification DAG**:
   `Trace.Attr` / `RC11` → `Spec.{Basic,Features}` → `Spec.Lifecycle.*` & `Spec.Virtqueue.*` → `Spec.Transport.*` → `Spec.Device.*`.
   `LeanVirtio.lean` imports `Spec`, `Proofs`, `Ambiguities`, and `RC11`, and never imports `Oracle` or `Tools`.
2. **Trusted Spec Surface (`Spec/` vs. `Proofs/`)**:
   `LeanVirtio/Spec/` holds only executable (`Bool`/`Except`) and declarative (`Prop`/`inductive`)
   specification definitions (plus minimal `Decidable` / termination obligations required to elaborate
   those definitions). All equivalence (`*_iff`), safety, confinement, and liveness theorems live in
   `LeanVirtio/Proofs/`, mirroring `Spec/` 1:1.
3. **Per-Device Symmetry & Mandatory Proof Contract ([Rule S4](../tools/lint/README.md#rules-s1s5))**:
   Every concrete device `<Dev>` under `LeanVirtio/Spec/Device/<Dev>/` provides:
   - `LeanVirtio/Spec/Device/<Dev>/Protocol.lean` and `Runtime.lean`, exporting a
     `VirtioDeviceSpec <Cfg> <St>` value (defined in `LeanVirtio/Spec/Device/Interface.lean`)
   - `LeanVirtio/Proofs/Device/<Dev>/Protocol.lean` and `Runtime.lean`, exporting a
     `VirtioDeviceInvariants` and an unconditional, standard-axiom `theorem` proving
     `VirtioDeviceLawful <devSpec> <devInv>` (defined in `LeanVirtio/Proofs/Device/Interface.lean`,
     enforced fail-closed by Rule **S4e**). Proving `VirtioDeviceLawful` automatically grants all
     universal PCI/MMIO trace invariant, guest-RAM confinement, reset, per-queue reset isolation,
     pre-`DRIVER_OK` gating, §3.4.1 `SUSPEND` config-write rejection, zero-config-space invariance,
     and `FEATURES_OK` queue-narrowing theorems.
   - `LeanVirtio/Proofs/Witnesses/Device/<Dev>.lean` (`pos_<dev>_*` and `neg_<dev>_*`)
   - `LeanVirtio/Ambiguities/<Dev>.lean`
4. **Generated Artifacts**:
   Uncommitted generated outputs live strictly in `.lake/`, `build/` (`export.json`, `sentences.json`,
   `trace.json`), and `dist/` (`index.html`).

## Adding a New Chapter 5 Device Type

When adding a new concrete VirtIO 1.4 device `<Dev>` (for example, `Block` §5.2 or `Net` §5.1):

1. **Trusted Spec (`LeanVirtio/Spec/Device/<Dev>/{Protocol,Runtime}.lean`)**:
   - Define the static `DeviceProfile`, pure `DeviceProtocol`, and executable/declarative config checks.
   - Instantiate `def <dev>DeviceSpec : VirtioDeviceSpec <Cfg> <St>` (`LeanVirtio/Spec/Device/Interface.lean`)
     supplying all 7 executable hooks: `profile`, `configValid`, `transportConfigCompat`, `protocol`,
     `initConfigBytes`, `onConfigWrite`, and `onFeaturesLockedQueues`.
   - Export via `LeanVirtio/Spec/Device.lean`.
2. **Mandatory Contract Proof (`LeanVirtio/Proofs/Device/<Dev>/{Protocol,Runtime}.lean`)**:
   - Define `def <dev>DeviceInvariants : VirtioDeviceInvariants <dev>DeviceSpec`
     (`ConfigValid`, `TransportConfigCompat`, `StateInv`, `FeaturesLockedInv`).
   - Prove an unconditional, standard-axiom theorem (enforced fail-closed by CI Rule **S4e**):
     `theorem T_<dev>_device_lawful : VirtioDeviceLawful <dev>DeviceSpec <dev>DeviceInvariants`.
   - Its 20 obligations span 5 groups:
     1. *Static Profile & Identity*: non-zero Device ID, queue count bounds (`0 < minQueues ≤ U16_MOD`),
        device-specific feature bits strictly within §2.2 slots (`0..23 ∪ 50..127`), feature dependency
        slot validity, zero-config-space coherence, and `protocol.profile` equality.
     2. *Executable ↔ Declarative Config Equivalences*: `configValid_iff`, `transportConfigCompat_iff`.
     3. *State & Lifecycle Preservation*: `initState_inv`, `onReset_preserves_inv`, `onReset_idempotent`,
        `onQueueReset_preserves_inv`, `onFeaturesLocked_sound`, `handleChain_preserves_inv`,
        and `handleChain_oob_queue_faults`.
     4. *Config-Space & Queue-Narrowing Hook Safety*: `initConfigBytes_length`, `onConfigWrite_preserves_inv`,
        `onConfigWrite_suspended_not_handled` (§3.4.1), `onConfigWrite_empty_config_not_handled` (§2.5),
        and `onFeaturesLockedQueues_sound`.
     5. *Constructive Non-Vacuity & Dual-Polarity Reachability*: `pci_config_inhabited`,
        `mmio_config_inhabited`, `chain_completion_inhabited`, and `chain_fault_inhabited`.
   - Once proved, `<dev>` automatically inherits all universal PCI & MMIO theorems from
     `LeanVirtio/Proofs/Device/Interface.lean` (`VirtioPciInv`/`VirtioMmioInv` trace preservation,
     end-to-end guest-RAM confinement, full reset soundness, per-queue reset isolation, pre-`DRIVER_OK`
     gating, §3.4.1 `SUSPEND` config-write rejection, zero-config-space invariance, and `FEATURES_OK`
     queue-narrowing soundness).
3. **Witnesses, Traceability, & Mutation Coverage**:
   - Add `pos_<dev>_*` and `neg_<dev>_*` witnesses in `LeanVirtio/Proofs/Witnesses/Device/<Dev>.lean`
     (exercising all new `step*`/`run*`/`exec*` entrypoints and every constructor of multi-constructor inductives).
   - Add `traceability/ledgers/device_<dev>.toml`, `LeanVirtio/Ambiguities/<Dev>.lean`, and `S*`/`P*`/`M*`
     mutants in `tools/mutation/device.py`.
