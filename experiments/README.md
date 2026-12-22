# Device contracts

Build and audit the opt-in library from the repository root with the pinned
Lean toolchain.

```sh
lake build DeviceContracts
lake env lean experiments/Audit.lean
```

The build includes the examples in `Contracts.Tests`. The audit checks that the
four certificates and selected end-to-end examples are present. It fails if
any declaration in the imported `Contracts` modules depends on an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

Use `import Contracts` for the proofs, or import a single device such as
`Contracts.Proofs.Entropy`. The default library, oracle, and OASIS traceability
export keep their existing scope. In particular, Block and Net are experimental
profiles without a full clause mapping.

## What the certificates establish

`DeviceContract` specifies permitted observations and state changes.
`DeviceModel` provides the executable protocol and checks. A proof of
`DeviceLaws` relates them and supplies a reachable, successful poll for each
operation, including its effect on state or guest-visible bytes.

`DeviceLaws.serves` gives a one-step guarantee for valid, ready requests
under the invariant and the non-aliasing hypothesis. Queue admission
(`MayStart`) can be tested before inspecting the descriptor chain. Readiness
can depend on the entire request. For example, a pending packet permits
RX service, yet the posted buffer may be too small for that packet.

| Certificate in `LeanVirtio.Device` | Scope |
| --- | --- |
| `entropy_certified_iff` | Strict policy. Certification is equivalent to a nonempty source and a chunk limit other than zero. |
| `console_certified` | Valid strict configurations. Data and negotiated control queues, with separate mixed trace proofs for host events and emergency writes. |
| `Block.block_certified_iff` | Positive sector count. Single queue with IN, OUT, FLUSH and GET_ID. The reference backend distinguishes cache loss from reset. |
| `Net.net_certified` | One modern queue pair, no offloads or mergeable buffers. Disjoint RX fragments may form one buffer. The 1526-byte recommendation suffices for every modeled frame. |

## Boundaries

- A protocol witness allows arbitrary hook arguments. A legal transport setup
  needs its own trace. The MMIO examples exercise concrete configurations.
- Use `Net.model.poll`, `Net.stepPci` or `Net.stepMmio` for network service.
  The raw two-result handler cannot express waiting. The guarded paths defer
  empty RX without consuming descriptors, including retries of packed buffers.
- `Net.History.conservation` accounts for finite reset-free chain histories.
  TX records local acceptance. Delivery to another endpoint requires an
  explicit forwarding event. No fairness assumption forces future service.

To add a profile here, define its predicates and model in `Contracts.Spec`,
prove its certificate and device-specific effects in `Contracts.Proofs`, and
export the proofs from `Contracts.lean`. Import new regression modules in
`Audit.lean` and add the certificate to the required declarations.
