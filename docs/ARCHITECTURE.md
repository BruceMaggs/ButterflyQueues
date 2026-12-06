# Library organization and contribution guide

## Public entry points and implementations

```
ButterflyQueues/
  Queueing.lean                 convenience bundle of core topics
  Queueing/                     focused reusable entry points
  Applications/Butterfly.lean   application entry point
  *.lean                        existing proof implementations
examples/                       checked consumers of focused imports
verification/                   public API and proof audits
docs/                           current guides and theorem catalog
docs/archive/                   historical development diary
```

The public entry points use `public import` and retain existing declaration
names. Implementation files stay at their original paths to preserve the
large existing import graph and downstream compatibility. Existing flat
imports and `import ButterflyQueues` keep working. New consumers should
start with a focused `Queueing` module rather than the all-project root.

This is an API and navigation boundary, not a claim that all transitive
implementation dependencies have been physically separated. Some older
files combine abstract lemmas and application corollaries. In particular,
`Queueing.MarkedMeasures` is an explicit optional import for a file containing
both forms. The PS mean uses the LCFS common-workload reference. Implementation
filenames beginning with `LCFS` sometimes contain discipline-independent
source or FIFO lemmas; inspect the declaration and its assumptions.

## Mathematical organization

```mermaid
flowchart TD
  Q[Abstract queue and reversal criteria] --> PS[Unit-job stationary PS]
  Q --> LC[Unit-job stationary LCFS-PR]
  W[Loynes workloads and cycle stationarity] --> PS
  W --> LC
  LC --> M[Common unit-workload mean]
  M --> PM[Actual PS population mean]
  PS --> PM
  C[Feasible unit-service comparison] --> CMP[FIFO and concrete PS comparisons]
  PS --> CMP
  P[Poisson sources and joint routing laws] --> B[Butterfly application]
  PM --> B
  CMP --> B
  L[Campbell, Palm duration, Little] --> D[Physical delay identities]
  B --> D
```

This is a conceptual proof map, not a generated graph of every Lean import.
The [application guide](BUTTERFLY.md) names its concrete assembly points.

## Adding or maintaining reusable results

1. Put general statements at the weakest useful interface. Keep concrete
   service assumptions explicit and keep graph-specific conclusions in the
   application layer.
2. Preserve established theorem names and flat imports. Add a focused public
   import when introducing a new topic; avoid copying proofs into facades.
3. Update the theorem catalog with the exact declaration, model assumptions,
   zero-rate handling, and whether the result is conditional or instantiated.
4. Add a small consumer example using the focused import, and add its command
   to CI. Keep documented declarations in `verification/PublicAPI.lean`.
5. Run the build, consumer examples, and audits below. Do not introduce
   `sorry`, custom axioms, or new theorem assumptions to make a refactor pass.

Candidate distributions, abstract trace specifications, and constructors
whose hypotheses include a law identity should be labelled accordingly.
Avoid presenting them as unconditional results about a constructed queue.

## Verification

From the repository root:

```sh
lake build
lake env lean -j 1 examples/GenericQueue.lean
lake env lean -j 1 examples/ProcessorSharing.lean
lake env lean -j 1 examples/LCFSPreemptiveResume.lean
lake env lean -j 1 examples/DeterministicComparison.lean
lake env lean -j 1 examples/CampbellLittle.lean
lake env lean -j 1 verification/PublicAPI.lean
lake env lean -j 1 verification/PSAudit.lean
lake env lean -j 1 verification/PSNetworkDependencyAudit.lean
```

CI runs the same consumer checks after building. `PSAudit.lean` checks and prints
transitive axiom dependencies for the principal queue and application results,
including the general workload and marked-arrival results. It fails on any
axiom outside the allowed foundational set, including `sorryAx`.
The accepted foundational axioms are Lean's `propext`, `Classical.choice`, and
`Quot.sound`. `PSNetworkDependencyAudit.lean` separately checks that the public
butterfly bound uses the concrete PS mean and comparisons, and excludes the
former LCFS network comparison theorems. Axiom checks and proof-dependency
checks serve different purposes.
