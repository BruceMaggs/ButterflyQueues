# Stationary FIFO bounds for the hypercube

Import `ButterflyQueues.Applications.Hypercube`.

For independent external Poisson sources of rate λ, independent local-arrival
routing with diagonal probability p, unit-service FIFO diagonal queues, and
instantaneous straight transfers, the only load condition is **λp < 1**.
The constructed stationary system satisfies

* each outgoing directed edge: **E[Qₑ] ≤ λp/(1−λp)**;
* each physical node: **E[Qₓ] ≤ d λp/(1−λp)**.

The bounds include packets in service. The results include d=0, λ=0, p=0,
and p=1. There is no assumption that λ(1−p)<1. Both extended nonnegative
expectations and ordinary real expectations are provided; integrability is
proved, rather than assumed.

## Public theorems

[HypercubeStationaryFifo.lean](../ButterflyQueues/HypercubeStationaryFifo.lean)
is the main entry point, in namespace `ButterflyQueues.HypercubeStationaryFifo`.

| Declaration | Result |
| --- | --- |
| `canonical d λ p hLoad` | Concrete stationary mixed-service FIFO system, with endpoint constructors. |
| `edgePopulation`, `expectedEdge` | Population and stationary expectation of one outgoing directed edge. |
| `nodePopulation`, `expectedNode` | Sum over the node's d outgoing edge queues. |
| `per_edge_bound` | Stationary edge bound for every d, λ and p with λp<1. |
| `per_node_bound` | Stationary node bound, with no queue-population independence assumption. |
| `real_per_edge_bound`, `real_per_node_bound` | Integrability and the corresponding real-expectation inequalities. |
| `interior_straight_zero` | Every straight workload is identically zero in the mixed stationary construction. |
| `zero_routing_paths` | At p=0 the actual FIFO protocol has zero edge population for every arrival path. |

The topology has d+1 butterfly vertex levels and **d transmitting service
levels**. A hypercube node x simulates butterfly row x. Its outgoing edge in
bit i corresponds to the diagonal queue at service level i and row x. Straight
arcs are local zero-duration transfers. There is no terminal service queue.
Opposite directions use separate outgoing queues.

The symbolic bounds and general summation/integrability lemmas remain available
in [HypercubeQueueBounds.lean](../ButterflyQueues/HypercubeQueueBounds.lean).
Its `node_bound_of_edge_bounds` is a conditional general-purpose lemma; the
main `per_node_bound` above discharges its premises for the constructed FIFO
network.

## Proof outline

1. Construct actual zero-duration marked paths on straight ports and unit-work
   stationary PS paths on diagonal ports. The complete joint Poisson input
   and output laws hold under λp<1, even when λ(1−p)≥1.
2. Construct the two-sided mixed FIFO network and couple finite-start FIFO
   paths to its jointly stationary history, preserving the original iid
   routing law. Identify the finite paths with ordinary Poisson-driven FIFO
   paths and their packet-count observations.
3. Convert the first diagonal queues to PS. FIFO monotonicity and conservation
   give the actual finite prefix-population inequality. The PS first level's
   exact stationary mean is 2^d λp/(1−λp).
4. Use the PS sample's actual departures to drive the FIFO tail. A measurable
   Poisson decoder and a measure-preserving port permutation connect that
   tail to the stationary FIFO construction; no replacement source is sampled.
5. Transfer bounded population observations to stationary limits. A uniform
   bound on the PS contribution suffices, without joint convergence in mean
   or an assumed finite stationary mean.
6. Rotate row-bit labels to identify the downstream stage order with prefix
   stage order. With Fₙ the stationary prefix mean and B=λp/(1−λp), prove
   **Fₙ₊₁ ≤ 2^d B + Fₙ**. Inductively establish finite prefix means, then
   cancel Fₙ to bound each level by 2^d B.
7. Row-translation symmetry makes all diagonal-queue means at a fixed level
   equal. Dividing the level bound gives B per directed edge. Summing the d
   outgoing edge queues gives dB per physical node.
8. Handle deterministic routing and zero traffic separately. At p=0 all
   packets take instantaneous straight transfers; at p=1 the changed straight
   ports receive no packets, so the actual finite arrival/departure paths
   equal the existing unit-service FIFO construction.

## Reusable implementation map

| Modules | Contents |
| --- | --- |
| [Hypercube](../ButterflyQueues/Hypercube.lean), [HypercubeFifoSimulation](../ButterflyQueues/HypercubeFifoSimulation.lean) | Bit-flip topology and physical edge/node accounting. |
| [FifoServiceTimes](../ButterflyQueues/FifoServiceTimes.lean), [BypassFifoNetwork](../ButterflyQueues/BypassFifoNetwork.lean), [BypassFirstLevelConversion](../ButterflyQueues/BypassFirstLevelConversion.lean) | Actual finite mixed FIFO paths, service-zero semantics and first-level conversion. |
| [InstantaneousPaths](../ButterflyQueues/InstantaneousPaths.lean), [BypassPSLayer](../ButterflyQueues/BypassPSLayer.lean) | Mixed PS paths, joint Poisson laws and exact PS means. |
| [BypassStationaryLayer](../ButterflyQueues/BypassStationaryLayer.lean), [BypassStationaryState](../ButterflyQueues/BypassStationaryState.lean), [BypassPoissonBoundary](../ButterflyQueues/BypassPoissonBoundary.lean) | Concrete two-sided stationary mixed FIFO construction. |
| [BypassFiniteStationaryCoupling](../ButterflyQueues/BypassFiniteStationaryCoupling.lean), [properties](../ButterflyQueues/BypassFiniteStationaryProperties.lean), [limits](../ButterflyQueues/BypassFiniteStationaryLimits.lean) | Finite-start coupling, routing-law preservation and bounded-observation convergence. |
| [BypassPositiveSource](../ButterflyQueues/BypassPositiveSource.lean), [BypassNativeFifoHistory](../ButterflyQueues/BypassNativeFifoHistory.lean), [BypassPhysicalObservations](../ButterflyQueues/BypassPhysicalObservations.lean) | Actual Poisson future-stream law, ordinary FIFO path law and packet-population limits. |
| [BypassFirstPopulationConversion](../ButterflyQueues/BypassFirstPopulationConversion.lean), [BypassFirstMeanComparison](../ButterflyQueues/BypassFirstMeanComparison.lean) | First-level population comparison and exact auxiliary mean. |
| [BypassDrivenFifoHistory](../ButterflyQueues/BypassDrivenFifoHistory.lean), [BypassPSBoundaryCoupling](../ButterflyQueues/BypassPSBoundaryCoupling.lean), [BypassPSTailLimits](../ButterflyQueues/BypassPSTailLimits.lean) | Stationary limits for tails driven by actual auxiliary departures. |
| [BypassExtendedSources](../ButterflyQueues/BypassExtendedSources.lean), [BypassFirstStepDecomposition](../ButterflyQueues/BypassFirstStepDecomposition.lean), [BypassFirstObservationTransport](../ButterflyQueues/BypassFirstObservationTransport.lean) | Full source/routing law transport and first-step decomposition. |
| [BypassStationaryRelabel](../ButterflyQueues/BypassStationaryRelabel.lean), [BypassBitRotation](../ButterflyQueues/BypassBitRotation.lean), [BypassWiredSymmetry](../ButterflyQueues/BypassWiredSymmetry.lean) | Stationary row relabeling, stage rotation and row symmetry. |
| [BypassStationaryExpectation](../ButterflyQueues/BypassStationaryExpectation.lean), [BypassStationaryRecurrence](../ButterflyQueues/BypassStationaryRecurrence.lean), [HypercubeMeanReduction](../ButterflyQueues/HypercubeMeanReduction.lean) | Truncation transfer, concrete recurrence and edge/node expectation algebra. |
| [BypassDegeneratePaths](../ButterflyQueues/BypassDegeneratePaths.lean) | Actual pathwise endpoint proofs, including empty and absent port streams. |

The `BypassWired*` modules expose an explicit stage-order parameter for reuse
with relabeled butterfly paths. All FIFO population and routing-law results
refer to routing by local arrival order, without matching fixed packet
identities across service disciplines.

## Slotted-time work

The complete stationary slotted hypercube application is described in
[SLOTTED_HYPERCUBE.md](SLOTTED_HYPERCUBE.md), with per-edge and per-node
bounds, a joint Poisson-source/routing-law certificate, and phase averages.

## Checks

```text
lake build
lake env lean -j 1 examples/Hypercube.lean
lake env lean -j 1 verification/HypercubeAudit.lean
lake env lean -j 1 verification/HypercubeNetworkDependencyAudit.lean
```

The axiom audit permits only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`. The dependency audit checks that the final hypercube bounds
use the concrete mixed-service comparison, source-law transport, actual
PS-fed tail limit and stationary recurrence, and do not use the original
all-unit-service network bound with its stronger load condition.
