# Reusing the library

## Build the repository

Install Lean through elan and have Git available. Open a terminal in the
repository checkout; elan reads `lean-toolchain` to select the pinned version.

The repository pins Lean `v4.37.0-rc1` in `lean-toolchain` and mathlib
`v4.37.0-rc1` in `lakefile.toml`. Use those files together.
From the repository directory:

```sh
lake exe cache get
lake build
lake env lean -j 1 examples/ProcessorSharing.lean
```

The first command downloads mathlib's compiled cache. A cold build can be
substantial. On a memory-constrained machine, set `LEAN_NUM_THREADS=1`
before building; the explicit `-j 1` above applies to the example checker.

## Choose an import

```lean
import ButterflyQueues.Queueing.ProcessorSharing
```

The public modules are listed in the [theorem catalog](THEOREMS.md).
`ButterflyQueues.Queueing` is a convenience bundle for core topics.
The optional `Queueing.MarkedMeasures` entry point has heavier application
dependencies. `ButterflyQueues.Applications.Butterfly` exposes the application.
The original `import ButterflyQueues` and all existing flat imports continue
to work.

Read [examples/ProcessorSharing.lean](../examples/ProcessorSharing.lean) for
checked examples of the certificate, Poisson departures, exact positive-rate
mean, and mean bound including zero traffic. Other examples demonstrate
[generic certification](../examples/GenericQueue.lean),
[LCFS-PR](../examples/LCFSPreemptiveResume.lean),
[deterministic comparison](../examples/DeterministicComparison.lean), and
[Campbell/Little](../examples/CampbellLittle.lean).

## Use another Lake project

Add this repository as a Git dependency and pin a revision containing the
public entry points. For a `lakefile.lean`, the dependency has this form:

```lean
require ButterflyQueues from git
  "https://github.com/BruceMaggs/ButterflyQueues.git" @ "<commit-containing-these-modules>"
```

Replace the placeholder with a published commit hash. Align the consuming
project's Lean and mathlib versions with the pinned repository versions,
then run `lake update` and import a focused module as above. Local edits
become available to Git consumers after they are committed and pushed.

## Interpret the statements

Rates use `NNReal`; strict load inequalities usually coerce them to `ℝ`.
Extended nonnegative expectations use `ENNReal` and `∫⁻`; ordinary real
expectations use `∫`. Integrability is proved separately where required.
Population includes customers receiving service. See the catalog for
service-time assumptions and the distinction between exact means, bounds,
stationarity, and convergence.

The probability-model constructors are noncomputable. Put data definitions
using them in a `noncomputable section`, as in the PS and LCFS examples.
Declarations retain their `ButterflyQueues` namespaces; use full names or
`open ButterflyQueues`. When working directly with residual lists, the scoped
measurable-list instances are enabled by
`open scoped ButterflyQueues.FiniteListSpace`.
