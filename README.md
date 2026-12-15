# ButterflyQueues

Lean 4 / mathlib proofs of queueing theory, with a butterfly-network application.

The reusable results include quasi-reversibility and Poisson departures for
unit-job PS and LCFS-PR queues, their stationary means, FIFO comparisons,
Loynes workload coupling, and Campbell/Palm/Little identities.

## Start here

- [Build and reuse examples](docs/GETTING_STARTED.md)
- [Theorem catalog and exact assumptions](docs/THEOREMS.md)
- [Architecture and contribution guide](docs/ARCHITECTURE.md)
- [Butterfly theorem and proof map](docs/BUTTERFLY.md)
- [Slotted-time butterfly bounds and joint input/routing law](docs/SLOTTED_TIME.md)
- [Slotted-time hypercube edge and node bounds](docs/SLOTTED_HYPERCUBE.md)

```lean
import ButterflyQueues.Queueing.ProcessorSharing

#check ButterflyQueues.PSQuasiReversibility.certifiedStable
#check ButterflyQueues.PSQuasiReversibility.stable_poisson_departures
#check ButterflyQueues.PSPopulationMean.population_mean
#check ButterflyQueues.PSPopulationMean.meanBoundStable
```

Choose another focused import from `ButterflyQueues.Queueing`, or use
`ButterflyQueues.Queueing` as a core convenience bundle. Import
`ButterflyQueues.Applications.Butterfly` for the network application.
Existing imports and theorem names remain valid.

## Scope of the concrete queue results

The PS and LCFS-PR constructions have one server, one customer class,
deterministic unit-work jobs, and Poisson arrivals at a nonnegative rate
strictly below one. Their full causal states are residual-work lists.
Both have certified quasi-reversibility and Poisson departures. The stationary
mean population, including service, is `rho / (1-rho)`; with these units,
`rho` is the arrival rate. Exact positive-rate mean theorems and zero-rate
models are separate from the generic integrable mean-bound interface.

The abstract queue and reversal interfaces support other disciplines when
their hypotheses are proved. General service distributions, a general network
product-form theorem, and the actual geometric PS population-law identity are
not supplied by the concrete results currently cataloged.

## Butterfly result

For independent rate-`lambda` Poisson external sources and independent local
arrival routing with crossed-port probability `p`, the stationary expected
total FIFO population at each switch is at most

```
lambda*p/(1-lambda*p) + lambda*(1-p)/(1-lambda*(1-p)),
```

assuming `lambda * max(p, 1-p) < 1`. The proof covers zero traffic and both
deterministic-routing endpoints. It uses PS as the network comparison
discipline and does not require product form. The application guide links
the stationary construction, finite-start convergence, comparison, and delay
identities.

## Check the development

Lean and mathlib are pinned to `v4.37.0-rc1` by `lean-toolchain` and
`lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean -j 1 examples/ProcessorSharing.lean
lake env lean -j 1 verification/PublicAPI.lean
lake env lean -j 1 verification/PSAudit.lean
lake env lean -j 1 verification/PSNetworkDependencyAudit.lean
```

CI also checks the other focused-import examples. The axiom audit checks
transitive dependencies against Lean's standard foundational axioms; the
separate dependency audit checks the PS substitution in the public network
proof. See the contribution guide for the complete check list.

The former chronological README is preserved in the
[historical development log](docs/archive/DEVELOPMENT_LOG.md). Its intermediate
claims are historical; the theorem catalog describes the current public API.

The [hypercube extension](docs/HYPERCUBE.md) proves stationary FIFO bounds with zero-service straight transfers: λp/(1−λp) per outgoing directed edge and dλp/(1−λp) per node, assuming only λp<1, including all routing and zero-traffic endpoints.
