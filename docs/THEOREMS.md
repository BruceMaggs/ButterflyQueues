# Queueing theorem catalog

All names below have the prefix `ButterflyQueues.`. Existing namespaces and
flat implementation imports remain valid. The public import modules group
results without renaming declarations. `verification/PublicAPI.lean` checks
the names through these entry points, and `examples/` checks actual reuse.

## Imports by topic

| Import after `ButterflyQueues.` | Purpose |
| --- | --- |
| [Queueing.QuasiReversibility](../ButterflyQueues/Queueing/QuasiReversibility.lean) | Abstract queue certificates and reversal criteria |
| [Queueing.ProcessorSharing](../ButterflyQueues/Queueing/ProcessorSharing.lean) | Concrete stationary unit-job PS queue and mean |
| [Queueing.LCFSPreemptiveResume](../ButterflyQueues/Queueing/LCFSPreemptiveResume.lean) | Concrete stationary unit-job LCFS-PR queue and mean |
| [Queueing.FIFO](../ButterflyQueues/Queueing/FIFO.lean) | Unit-work FIFO recurrences and bilateral construction |
| [Queueing.Stationarity](../ButterflyQueues/Queueing/Stationarity.lean) | Loynes coupling, workload convergence, cycle laws |
| [Queueing.PointProcesses](../ButterflyQueues/Queueing/PointProcesses.lean) | Two-sided Poisson sources, joint merging and routing laws |
| [Queueing.CampbellLittle](../ButterflyQueues/Queueing/CampbellLittle.lean) | Stationary marked packets, Palm durations, Campbell and Little |
| [Queueing.DeterministicComparison](../ButterflyQueues/Queueing/DeterministicComparison.lean) | Feasible unit-service traces and FIFO departure order |
| [Queueing.Comparison](../ButterflyQueues/Queueing/Comparison.lean) | Concrete FIFO/PS population and departure comparisons |
| [Queueing.MarkedMeasures](../ButterflyQueues/Queueing/MarkedMeasures.lean) | Optional random-measure formulation; currently imports application corollaries |
| [Applications.Butterfly](../ButterflyQueues/Applications/Butterfly.lean) | Butterfly stability, physical delays, stationary population bound |

## Discipline-independent interface

Implementation: [QuasiReversibleNode.lean](../ButterflyQueues/QuasiReversibleNode.lean).

| Declaration | Meaning and premises |
| --- | --- |
| `QuasiReversibleNode.Queue` | Probability model with full state, population observable, Poisson input, and joint stationarity |
| `QuasiReversibleNode.CertifiedQueue` | Adds future-input independence, past-output independence, and a Poisson-output certificate |
| `QuasiReversibleNode.certify_from_time_reversal` | Builds the certificate from a measure-preserving reversal, state involution, swapped event law, and causality |
| `QuasiReversibleNode.certify_from_reversed_model` | Allows the reversed queue to use a different state space or discipline |
| `QuasiReversibleNode.quasi_reversible_at` | Transfers the certified independence properties to each stationary observation time |
| `QuasiReversibleNode.poisson_departures` | Exposes the already established output certificate |
| `QuasiReversibleNode.MeanBound.at_time` | Transfers an integrable population bound at zero to every stationary time |

The interface stores Poisson output explicitly. Concrete PS and LCFS-PR
certifications prove it using reversal. A new discipline must supply those
proofs and its own mean analysis; a network product-form theorem is not
provided by this interface. Replacing PS in the butterfly proof also
requires the corresponding FIFO comparison and routing-law arguments.

## Processor sharing

Implementations: [PSQuasiReversibility.lean](../ButterflyQueues/PSQuasiReversibility.lean),
[PSPopulationMean.lean](../ButterflyQueues/PSPopulationMean.lean),
[PSStablePaths.lean](../ButterflyQueues/PSStablePaths.lean).

Model: one unit-capacity server, one class, Poisson arrivals, deterministic
unit-work jobs, and egalitarian PS. The full causal state is a residual-work
list. With these units, the load `rho` equals the arrival rate.

| Declaration | Conclusion |
| --- | --- |
| `PSQuasiReversibility.certifiedStable` | Concrete certificate for every `rate : NNReal` with `(rate : ℝ) < 1`, including zero |
| `PSQuasiReversibility.stable_quasi_reversible_at` | Certified independence at every real observation time |
| `PSQuasiReversibility.stable_poisson_departures` | Full Poisson departure-process law at the input rate |
| `PSPopulationMean.population_mean` | Exact ordinary stationary mean `rate / (1 - rate)` for positive stable rate |
| `PSPopulationMean.population_integrable` | Integrability of the actual stationary population |
| `PSPopulationMean.population_lintegral` | Exact extended nonnegative mean for positive stable rate |
| `PSPopulationMean.meanBoundStable` | Integrable bound in the generic queue interface, including zero |
| `PSPopulationMean.zero_mean` | Exact mean zero for the empty certified queue |
| `PSStablePaths.population_mean` | Exact extended mean on the uniform stable path model, including zero |

The mean is proved for the constructed queue. Its proof uses PS full-state
reversal and a common unit-workload mean established using the LCFS reference.
The actual full PS population law has not been identified as geometric in
this development; candidate residual-law calculations are not that theorem.
General service distributions and arbitrary deterministic job sizes are not
covered by these concrete certificates.

## LCFS with preemption and resume

Implementations: [LCFSQuasiReversibility.lean](../ButterflyQueues/LCFSQuasiReversibility.lean),
[LCFSPopulationMean.lean](../ButterflyQueues/LCFSPopulationMean.lean).

The concrete model again has one server, one class, and deterministic unit
work, with preemptive-resume LCFS service. Stable means `(rate : ℝ) < 1`.

| Declaration | Conclusion |
| --- | --- |
| `LCFSQuasiReversibility.certifiedStable` | Certificate including the empty zero-rate model |
| `LCFSQuasiReversibility.stable_quasi_reversible_at` | Independence at each stationary time |
| `LCFSQuasiReversibility.poisson_departures` | Full Poisson output law for positive stable rates; the stable certificate also covers zero |
| `LCFSPopulationMean.joint_population_mean` | Exact positive-rate mean `rate / (1 - rate)` on the constructed joint model |
| `LCFSPopulationMean.meanBoundStable` | Generic integrable mean bound, including zero |

## FIFO and stability

Implementations: [Fifo.lean](../ButterflyQueues/Fifo.lean),
[CycleStationarity.lean](../ButterflyQueues/CycleStationarity.lean),
[TwoSidedFifo.lean](../ButterflyQueues/TwoSidedFifo.lean),
[Loynes.lean](../ButterflyQueues/Loynes.lean).

| Declaration | Conclusion and premises |
| --- | --- |
| `fifoDeparture_mono` | Advancing coordinates of a finite-start unit-work arrival stream can only advance FIFO departures |
| `CycleStationarity.law_probability` | Length-biased cycle sampling defines a probability under its measurability and cycle-length normalization hypotheses |
| `CycleStationarity.law_stationary` | The cycle construction is stationary under its stated base invariance and time-shift consistency hypotheses |
| `TwoSidedFifo.departure_recursion` | Bilateral unit-work FIFO recurrence under `BackwardStable` |
| `TwoSidedFifo.eventually_truncatedWaiting_eq` | Finite-past waiting workloads eventually agree with the bilateral construction under its stated hypotheses |
| `Loynes.eventually_couple_backward_ae` | Almost-sure eventual workload coupling under forward/backward negative drift and finite nonnegative initial work |
| `Loynes.workload_tendstoInDistribution` | Arrival-epoch workload convergence to the same stationary law, assuming measurable stationary increments and forward/backward drift |

These generic workload statements do not assert general continuous-time
G/G/1 network stability. The concrete butterfly convergence result is
`WalrandStability.continuous_tendstoInDistribution`; its finite initial
configurations, routing, and load assumptions are described in
[the application guide](BUTTERFLY.md).

## Comparisons

Implementations: [Routing.lean](../ButterflyQueues/Routing.lean),
[Merge.lean](../ButterflyQueues/Merge.lean),
[ServiceComparison.lean](../ButterflyQueues/ServiceComparison.lean),
[FifoPSPopulation.lean](../ButterflyQueues/FifoPSPopulation.lean),
[PSStationaryTails.lean](../ButterflyQueues/PSStationaryTails.lean).

| Declaration | Conclusion and premises |
| --- | --- |
| `selectDepartures_mono` | A common selection of departure ranks preserves coordinatewise time order |
| `mergeArrivals_mono` | Chronological merging preserves coordinatewise order in both input streams |
| `UnitServiceTrace.fifoDeparture_le` | FIFO's indexed departures are no later than a feasible unit-work, unit-capacity trace, with ordered nonnegative arrivals |
| `ProcessorSharingTrace.selectedDeparture_le` | The trace-specification comparison survives a shared selection of completion ranks |
| `FifoPSPopulation.population_le_ps` | Stationary FIFO population is bounded by causal PS population on a common stable bilateral input, at a bracketed observation time |
| `PSStationaryTails.fifo_le_replay` | Actual empty-start FIFO departures precede the stationary PS output tail after removing a finite initial segment, almost surely on the positive-rate stable PS model |

Routing in the butterfly model is by local arrival order into separate output
queues. A statement about departure ranks does not, by itself, identify the
departing packets across disciplines.

## Point processes and marked arrivals

| Declaration | Conclusion and premises |
| --- | --- |
| `PoissonMergeFamily.joint_law` | Disjoint finite groups of independent Poisson sources yield the joint merged Poisson law |
| `RoutedPoissonSourceLaw.joint_law` | Joint independent port laws after independent Bernoulli routing of the original Poisson source |
| `MarkedCampbell.StationaryPackets.campbell` | Campbell formula for measurable nonnegative rewards from stationary marked packets with finite time intensity |
| `MarkedCampbell.StationaryPackets.little_law` | Extended stationary population equals arrival rate times Palm mean duration |
| `MeasureCampbell.Process.campbell` | Random marked-measure version under stationarity and finite time intensity |
| `MeasureCampbell.Process.little_law` | Physical marked-measure population identity |

Implementations: [PoissonMergeFamily.lean](../ButterflyQueues/PoissonMergeFamily.lean),
[RoutedPoissonSourceLaw.lean](../ButterflyQueues/RoutedPoissonSourceLaw.lean),
[Campbell.lean](../ButterflyQueues/Campbell.lean),
[MeasureCampbell.lean](../ButterflyQueues/MeasureCampbell.lean).
Durations may depend on the trajectory. The Palm duration law is constructed
from unit-window mark intensity; independence of durations from arrivals is
not a premise. The lower-level `LittleLaw.CampbellArrivals` interface assumes
a Campbell identity; use `StationaryPackets` when starting from stationarity.

## Current scope

The concrete PS/LCFS certificates concern unit-work jobs. A general network
product-form theorem and an identification of the actual geometric PS
population law are not currently supplied. The butterfly application proves
the stated stationary expectation bound without product form. Historical
development notes are archived and are not the current theorem inventory.
