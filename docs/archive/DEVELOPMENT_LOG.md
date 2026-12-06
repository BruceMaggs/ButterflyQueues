# Historical development log

Archived README before the public-library organization. Entries record
historical states and may be superseded. For current claims, use the
[README](../../README.md) and [theorem catalog](../THEOREMS.md).

## Verified stationary queue-size bound using PS

`ButterflyQueues.CanonicalFifoButterfly.queue_size_bound` in `ButterflyQueues/CanonicalFifoButterfly.lean` proves the stationary expected total FIFO population at every switch is at most

`lambda*p/(1-lambda*p) + lambda*(1-p)/(1-lambda*(1-p))`.

The hypotheses are a nonnegative Poisson source rate, a routing probability in [0,1], and `lambda * max(p,1-p) < 1`. Every positive service dimension is covered (the theorem writes it as `k+1`). The model has two separate unbounded unit-work FIFO output queues at each switch, routing by local arrival order, and the population includes jobs in service. The canonical stationary system uses the constructed interior FIFO network, the deterministic-path boundary network, or the genuine empty zero-rate system. No comparison, source/routing identification, convergence, finite-mean, or recurrence hypothesis is supplied to the theorem.

The proof analyzes processor sharing (PS) as the auxiliary discipline, proves the concrete FIFO-to-PS departure comparison and first-level prefix conversion, identifies the original joint routed-input law, transfers bounded observations through actual stationary couplings, removes cutoffs by monotone convergence, and uses the labelled butterfly block decomposition and address symmetry. The resulting direct stationary population proof establishes the main queue-size bound. The physical external-packet Palm duration law and expected-delay recurrence are also proved in JourneyPalmMean. The duration law is constructed by following the original external birth records through the actual stationary FIFO network, with the original local-arrival-index routing. The queue-size theorem has no additional law-identification, comparison-limit, recurrence, or mean-bound premise.

Checkpoint 093 also proves `CanonicalFifoButterfly.integrable_population` and `real_queue_size_bound`, so the same bound holds for the ordinary real-valued expectation. `BilateralFifoPopulation` identifies the actual two-sided FIFO packet-lifetime count with the ceiling of remaining work, at all real observation times, and bounds unit-window arrival/departure counts by nearby populations.

Final verification at checkpoint 115: the full `lake build` passed (7337 jobs). `FinalButterflyAudit.lean` checks the main bound, ordinary expectation and integrability, physical Palm probability and Little identity, LCFS delay recurrence and real-valued delay difference, first-stage bound, finite cumulative means, packet marginals, and boundary/zero cases transitively. All audited dependencies use only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; no custom axioms or `sorry` occur in the proof. The progress sections below are chronological records; earlier references to unfinished Palm/delay work are superseded by checkpoint 115.

## Verified unit-job PS quasi-reversibility (checkpoint 172)

`PSQuasiReversibility.certifiedStable` supplies the generic `CertifiedQueue`
interface for the stationary single-server, single-class processor-sharing
queue with deterministic unit-work jobs and every Poisson rate `0 <= rate < 1`.
The state is the complete causal list of remaining service requirements.
`stable_quasi_reversible_at` proves independence from future arrivals and past
departures at every stationary observation time; `stable_poisson_departures`
proves the full Poisson departure-process law. The zero-rate case is an
explicit empty probability model. No reversal, reconstruction, source-law,
or past-output independence premise is supplied by the application.

For positive rates, `PSStationaryReversal.state_reversed` identifies the
causal state under marked-path reversal with its residual reflection.
`PSSourceAllWindows`, `PSCycleStateReversal`, and `PSFiniteWindowReversal`
connect the original Poisson-driven state to finite physical PS traces in
both time directions; the stationary cycle law supplies the measure-preserving
reversal. `PSQuasiReversibility.certified` then applies the discipline-independent
reversal certification theorem.

Final verification at checkpoint 172: the full `lake build` passed (8689 jobs).
The 44-declaration transitive axiom audit includes the PS certificates,
full-state reversal, past-output independence, Poisson departures, zero case,
and the existing FIFO butterfly bound. Every audited result uses only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom
appears in these dependencies.

## Verified PS stationary mean and butterfly substitution (checkpoint 186)

`PSPopulationMean.population_mean` proves that the actual stationary unit-job
PS queue has mean population `rate / (1 - rate)` for `0 < rate < 1`.
`population_integrable` proves finiteness, `population_lintegral` supplies the
extended nonnegative expectation, and `meanBoundStable` covers every stable
nonnegative rate through the generic quasi-reversible queue interface.
`PSStablePaths` provides a uniform marked-path probability model including
the empty zero-rate queue. These results concern the constructed causal PS
state, rather than only a candidate invariant distribution.

`UnitResidualWork` proves discipline-independent unit-work accounting and
residual-complement identities. `UnitWorkloadMean` identifies the common
FIFO/PS/LCFS workload and its stationary mean, reusing the verified LCFS
single-queue workload reference. Full PS state reversal then yields the
PS population mean. This proof does not yet identify the entire PS
population distribution as geometric.

`PSAuxiliarySwitch`, `PSAuxiliaryLayer`, `PSPoissonMerges`, and
`PSButterflyComponents` construct actual independent stationary PS output
queues, identify the original joint routed Poisson input law, and prove
that butterfly wiring supplies independent Poisson sources to every
smaller downstream component, jointly with independent routing marks.
The mean switch population is exactly the paper's bound, including
`rate = 0`, `p = 0`, and `p = 1` under the stated load condition.

`FifoPSPopulation` compares stationary FIFO and PS populations on a common
input; `PSVirtualFifoComparison` compares actual finite virtual-time PS
completion epochs with FIFO. `PSPopulationConservation`,
`PSFinitePopulationBalance`, `PSSourceAtWindows`, and
`PSCyclePopulationBalance.path_balance` connect physical event records to
causal states and prove exact stationary PS population accounting.
`FifoPSFutureComparison` bounds empty-start FIFO population by the PS
population on the same bilateral source. `PSStationaryTails.fifo_le_replay`
then proves the concrete departure-rank comparison after discarding the
finite number of jobs initially present in PS, without an abstract service
trace premise. The remaining tail is a finite-prefix modification of the
actual Poisson output stream.

`PSBoundaryCoupling`, `PSBoundaryRouting`, `PSBoundaryStateLaw`, and
`PSPhysicalTailLimits` propagate the actual adjusted PS streams through
all downstream FIFO merges and routing while retaining the original law.
`PSFirstPrefixConversion` proves the concrete prefix comparison;
`PSFirstExpectation` supplies its stationary PS root means.
`RoutedPoissonLayerLaw` and `PSFifoObservationTransport` identify the
original FIFO input law on the PS sample space.
`PSOriginalFifoDecomposition` and `PSGlobalPopulationObservations` assemble
the stationary comparison. `StationaryPrefixRecurrence.recurrence` now
uses that PS comparison, and `BoundaryFirstMean.mean_bound` uses
`PSPoissonFifoPopulationComparison` at both deterministic-routing endpoints.
Thus the public `CanonicalFifoButterfly.queue_size_bound`, its real-valued
version, and integrability result now use PS as the network auxiliary.

Final verification at checkpoint 186: the full `lake build` passed
(8753 jobs). The 107-result transitive axiom audit reported only `propext`,
`Classical.choice`, and `Quot.sound`, with no custom axioms or `sorryAx`.
A separate traversal of the main theorem's 5386 project dependencies
confirmed that the actual PS mean, PS first-level conversion, PS stationary
prefix comparison, and PS boundary comparison occur in its proof, and
that all five former LCFS network comparison results checked by the audit
are absent. The common single-queue workload reference described above
still reuses the LCFS mean; this does not replace the PS network comparison.

The reusable verification files are `verification/PSAudit.lean` and
`verification/PSNetworkDependencyAudit.lean`. After `lake build`, run:

```
lake env lean -j 1 verification/PSAudit.lean
lake env lean -j 1 verification/PSNetworkDependencyAudit.lean
```

The earlier PS progress entries below are chronological; their statements
that quasi-reversibility remains unfinished are superseded by checkpoint 172.
References to an unfinished PS mean or network substitution are superseded
by checkpoint 186.
Identifying the actual PS geometric population law and substituting PS for
the LCFS-PR auxiliary queue in the butterfly bound are separate remaining work.
## Packet accounting and marked time transport (checkpoint 094)

`RoutedFifoPacketAccounting` identifies the actual retained first-level packet lifetimes and every constructed downstream FIFO extension with their workload-derived populations. The downstream almost-sure result derives stability from the existing layer's rate invariant and fresh routing law. `StationaryMarkedTransport` extends stationary marked-measure factorization to arbitrary measurable mark spaces, obtains compact-time finiteness from one finite unit-window count, and proves that a finite mark-dependent time displacement preserves the marked first-moment measure and all unit-window nonnegative rewards. No independent sojourn-mark assumption is used.

The full build passed (7289 jobs). `MarkedTransportAudit.lean` checks these results transitively with only `propext`, `Classical.choice`, and `Quot.sound`. Assembly of the physical Palm delay identities and explicit delay recurrence remains ongoing.

## Concrete stationary marked FIFO history (checkpoint 095)

`StationaryPacketHistory.native` attaches actual local marked packet measures to every retained level of `NativeFifoHistory.model`, the same stationary process used in the final bound. Its constructors prove measurability, covariance under the common time shift, and almost-sure equality of packet-lifetime population and workload-derived count. The resulting marked first-moment measures are stationary. `native_switch_mean_bound` proves the bound for the actual physical marked population with no accounting premise.

The full build passed (7291 jobs); `StationaryPacketHistoryAudit.lean` checks six transitive results using only Lean's standard axioms. Palm arrival-rate calibration and the physical cumulative-delay recurrence remain unfinished.

## Finite physical marked intensities (checkpoint 096)

`StationaryPacketService` proves that all actual native FIFO packet measures have unit-service duration support, that unit-window arrivals remain present at the window's right endpoint, and that physical marked populations have stationary expectations. `native_finite_time` derives finite expected packet-arrival counts on every compact time interval from the concrete queue-size bound. Finite marked intensity is no longer an application assumption for the native model.

The full build passed (7293 jobs); `StationaryPacketServiceAudit.lean` checks six transitive results with only the standard Lean axioms.

## Concrete FIFO Palm laws and Little's identity (checkpoint 097)

`MeasureCampbell` derives marked-measure Campbell accounting, constructs the normalized unit-window Palm duration probability (with a zero-rate convention), and proves Little's identity. `MeasureCampbell.native` instantiates the process with the actual marked queues of the native stationary FIFO butterfly. `native_little_law` identifies each actual workload-derived mean queue count with its constructed arrival intensity times its physical Palm mean sojourn, with no missing Campbell, duration-law, finite-intensity, or count-accounting premise.

The full build passed (7295 jobs); `ConcreteFifoLittleAudit.lean` verifies six transitive results using only the standard Lean axioms. The exact calibration of those arrival intensities to the original lambda/p parameters and the external-arrival cumulative-delay recurrence remain ongoing.

## Physical flow balance and fresh-routing means (checkpoint 098)

`PacketFlowBalance` proves equality of the arrival and departure first-moment measures by displacing each actual marked packet to its departure epoch. It proves first-moment thinning for arbitrary measurable upstream arrival streams under the original independent local-arrival-index routing product law, identifies the concrete first-level Poisson arrival means, and applies thinning to actual downstream packet measures on both the original and full-measure regular-path spaces.

The full build passed (7297 jobs); `PacketFlowBalanceAudit.lean` checks seven transitive results with only the standard Lean axioms. The native network rate induction and cumulative external-arrival delay recurrence remain ongoing.

## Retained marked prefix marginals (checkpoint 099)

`NativePacketMarginals.prefix_intensity` proves that adding later FIFO levels leaves every earlier packet marked intensity unchanged. `process` constructs physical stationary Palm processes for every partial native network on its own original sample space; finite intensity is inherited from the completed network's proved marginal. The full build passed (7299 jobs), and the three transitive results in `NativePacketMarginalsAudit.lean` use only the standard Lean axioms.

## Concrete packet/output identities (checkpoint 100)

`NativePacketOutputs.native_last_output_identity` proves that every native FIFO prefix's last-level regular output streams count exactly the departures of its physical retained packet records in every measurable time region. The first-level result is transferred from the original source construction and canonical enumeration; the downstream result uses actual selected FIFO departures and proved drift. The full build passed (7301 jobs); `NativePacketOutputsAudit.lean` checks four transitive results with only standard Lean axioms.

## Calibrated physical FIFO Little's law (checkpoint 101)

`NativeRateCalibration.prefix_means` derives the exact arrival and departure first-moment measures at every FIFO prefix from the original first-level Poisson inputs, physical stationary flow balance, and independent fresh routing. `native_rate` proves that each retained queue's constructed Palm intensity is exactly its original routed rate (lambda*p or lambda*(1-p)). `calibrated_little_law` proves physical Little's law with those concrete rates and the constructed Palm sojourn laws. No downstream Poisson assumption is made.

The full build passed (7303 jobs); `NativeRateCalibrationAudit.lean` checks six transitive results and both public theorem types using only the standard Lean axioms. The external-packet cumulative-delay identification and explicit expected-delay recurrence remain unfinished; the all-cases queue-size bound was already proved independently above.

## Measurable history-dependent packet marking (checkpoint 102)

`SFinitePacketKernel.exists_sfinite_version` constructs an almost-surely equal s-finite kernel version of any random measure with sigma-finite mean. It applies to each concrete stationary FIFO marked process. `mapped` and `mapped_version_ae` certify measurable marking by a jointly measurable function of the entire network sample and a physical packet record, preserving its actual law almost surely. This supports retaining external packet histories through subsequent levels.

The full build passed (7305 jobs); `SFinitePacketKernelAudit.lean` checks six transitive results and two theorem types with only standard Lean axioms. The physical cumulative-delay construction remains ongoing.

## Whole packet/output measure identities (checkpoint 103)

`AlmostSureMeasureIdentity.real_measures_ae_eq` upgrades per-region almost-sure count equalities to one almost-sure equality of entire locally finite real-time random measures. `native_output_measures` applies it to the actual FIFO packet departures and indexed output streams, with one exceptional null set valid for every measurable observation region. The full build passed (7307 jobs); the three results in `AlmostSureMeasureIdentityAudit.lean` use only standard Lean axioms.

## Physical packet forwarding (checkpoint 104)

`PacketJourneyStep` gives measurable canonical time cuts and merge ranks, including tied incoming event times, and follows an upstream departure label into the next switch's actual local arrival index and routed FIFO departure. It proves the next departure is a physical output event and occurs at least one unit after that packet's arrival. Routing is evaluated at the new local arrival index.

The full build passed (7309 jobs); `PacketJourneyStepAudit.lean` checks seven transitive results with only standard Lean axioms. The cumulative packet-delay law and expected-delay recurrence remain ongoing.

## Packet forwarding time covariance (checkpoint 105)

`PacketJourneyCovariance` proves that canonical output indices, merged arrival ranks, fresh local routing decisions, and actual forwarded departures transform correctly under the common stationary time shift. The forwarding proof handles both incoming ports and coincident event times. The full build passed (7311 jobs); the six transitive results in `PacketJourneyCovarianceAudit.lean` use only standard Lean axioms.

## Measurable packet-hop transport (checkpoint 106)

`PacketJourneyTransport` recovers canonical labels from actual output epochs and transports entire physical packet measures through that recovery. Its measurable `advance` operation follows a packet's current output port and departure epoch into the next service level; it preserves time covariance, produces an actual output event, and adds at least unit delay on physical arrivals. The full build passed (7313 jobs); nine transitive results in `PacketJourneyTransportAudit.lean` use only standard Lean axioms.

## Actual native packet journeys and hop accounting (checkpoint 107)

`NativePacketJourney.journey` recursively follows each retained first-level birth record through the actual native FIFO prefix. It is jointly measurable in the network sample and packet, covariant under the common stationary shift, follows actual output events almost surely, and gains at least one unit of delay when a level is added. `RoutedHopAccounting.forwarded_time_measure` identifies the two incoming departure-time measures, transported through the local routing step, with the two actual local packet-record measures. Its duration mark is exactly the local FIFO sojourn.

The full build passed (7317 jobs); `NativeJourneyAccountingAudit.lean` checks nine transitive results and two theorem types with only standard Lean axioms. The physical cumulative-delay Palm expectation and recurrence remain ongoing.

## Stationary history-dependent packet images (checkpoint 108)

`StationaryPacketImage` constructs measurable marked images of actual packet processes using their certified s-finite kernel versions. A common measure-preserving shift and pathwise mark covariance give a stationary image law. Retaining the original birth epoch preserves the complete time-intensity measure, compact-time finiteness, and Palm rate. `toProcess` supplies the concrete Campbell/Palm process for duration marks transformed using the full network history.

The full build passed (7319 jobs); `StationaryPacketImageAudit.lean` checks seven transitive results with only standard Lean axioms.

## Physical external-arrival cumulative Palm laws (checkpoint 109)

`NativeCumulativeDelay.process` constructs the stationary marked/Palm process for elapsed time from an original external arrival to the actual departure at the end of a native FIFO prefix. The law is the measurable pushforward of the retained original birth records through the proved packet journey. `process_rate` gives the exact original routed arrival intensity; `physical_duration_ae` proves the duration is the actual elapsed time, with no clipping discrepancy. The physical journey cannot precede its birth.

The full build passed (7321 jobs); `NativeCumulativeDelayAudit.lean` checks seven transitive results and two theorem types with only standard Lean axioms. The remaining task is to identify the cumulative Palm means with local population accounting and finish the explicit expected-delay recurrence.

## Complete one-level physical departure conservation (checkpoint 110)

`RoutedDepartureFlow.positions_advance` transports the complete tagged upstream output-location/time measure through the actual butterfly forwarding operation and obtains exactly the next level's physical marked departures. It accounts for both incoming ports, local routing, and the address permutation induced by straight/vertical arcs. `native_output_strict` supplies the needed ordering for every concrete native FIFO prefix on its whole regular-path space.

The full build passed (7323 jobs); `RoutedDepartureFlowAudit.lean` checks six transitive results using only standard Lean axioms.

---
# ButterflyQueues

Lean 4 formalization of a queue-size bound for FIFO butterfly networks, using
processor-sharing comparison, stationary queueing theory, and Little's law.

## Completed LCFS-PR quasi-reversibility theorem

`ButterflyQueues/LCFSQuasiReversibility.lean` proves quasi-reversibility of the concrete source-driven stationary unit-work LCFS-PR queue for every stable Poisson arrival rate `0 ≤ λ < 1`. For positive rates, `certified` uses the original joint law and the entire list of residual service requirements as its state. Its certificate proves independence from future arrivals, independence from past departures, and the full independent Poisson departure-count law. `quasi_reversible_at` gives the result at every real observation time. `certifiedStable` includes the zero-rate empty probability model explicitly.

The proof uses the established stationary marked-path reversal and source-law identifications, actual finite-event queue dynamics, almost-sure eventual reconstruction of the residual stack from future departures, and a general independence limit theorem. No additional queue-law identification is assumed by the final theorem. The broader butterfly queue-size proof and the corresponding PS result are separate work.

Validation: `lake build` passes (7,059 build jobs). Run `lake env lean -j 1 LCFSQuasiReversibilityAudit.lean` to check the final theorem signatures and their transitive axiom dependencies. All audited results depend only on `propext`, `Classical.choice`, and `Quot.sound`.
## Target theorem

For a d-dimensional butterfly, packets arrive independently at each first-level
switch at Poisson rate lambda. Each local arrival independently chooses the
vertical output with probability p and the straight output with probability
1-p. Each output has a separate, unbounded FIFO queue and unit transmission
time. If lambda * max(p, 1-p) < 1, the intended stationary bound at every switch is

    E[Q] <= lambda*p / (1-lambda*p)
          + lambda*(1-p) / (1-lambda*(1-p)).

Q counts the packets in both output queues, including packets in service.
The complete end-to-end theorem is still under development.

The stationary output-law construction now covers every nonnegative source
rate and routing probability satisfying the target strict load condition.
The interior uses the stationary two-port extension; deterministic routing
uses active FIFO families with empty unused ports; zero arrivals give the
empty network. For positive rate, 0 < p < 1, and positive dimension, continuous-time
joint workload convergence from every fixed finite initial queue configuration
is now proved with a common stationary limit and the prescribed source/routing
law. Boundary convergence, a wrapper for arbitrary random finite initial laws,
full packet/population accounting, and the final expected queue-size bound remain
unfinished.

## Build

The Lean version is pinned in `lean-toolchain`; mathlib and transitive versions
are recorded in `lake-manifest.json`. With Elan and Git installed:

    lake exe cache get
    lake build

Use targeted imports when working in VS Code; importing all of mathlib can
consume substantially more memory. The current toolchain is Lean 4.37.0-rc1.

## Checked development

| Module | Checked result and scope |
| --- | --- |
| `Butterfly.lean` | Layered butterfly topology with straight and bit-flipping arcs. |
| `Fifo.lean` | Unit-service FIFO recurrence and arrival monotonicity. |
| `Routing.lean` | Shared index selection preserves time order; finite and empty streams are supported. |
| `Merge.lean` | Chronological merging preserves coordinatewise time order and retains simultaneous events. |
| `FifoNetwork.lean` | Earlier external arrivals cannot delay departures in an initially empty FIFO butterfly. |
| `ServiceComparison.lean` | FIFO completion-rank dominance for feasible unit-capacity service traces; PS specialization. This specifies traces, rather than constructing the PS dynamics. |
| `PaddedServiceComparison.lean` | Service comparison including finite and empty arrival streams. |
| `FirstLevelConversion.lean` | Replacing the first level by supplied PS traces delays departures throughout the initially empty network. |
| `CutPopulation.lean` | Departure counts and the population before a level cut, defined by conservation accounting. |
| `StationaryComparison.lean` | Transfer to stationary population and delay means, conditional on coupled stationary limits and appropriate accounting. |
| `LittleLaw.lean` | Deterministic customer-time identity and stationary Little's law from marked-arrival Campbell accounting. |
| `StationaryMarkedMeasure.lean` | Time-invariant marked intensity factors into Lebesgue time measure and unit-window mark measure. |
| `Campbell.lean` | Constructs a Palm duration law and proves Campbell's formula for a supplied stationary marked packet process with finite time intensity. Includes a time-shift/relabeling constructor. |
| `Loynes.lean` | Constructs the stationary arrival-epoch workload from two-sided stationary increments with negative drift; proves eventual coupling and convergence in distribution from every finite nonnegative initial workload. Derives forward drift from integrable independent identically distributed increments with negative mean. |
| `ExponentialMoments.lean` | Proves positivity, integrability, and mean reciprocal rate for exponential gaps, using the gamma density normalization. |
| `IIDInput.lean` | Constructs two-sided independent innovations; derives shift stationarity, forward/backward strong laws and drift, and workload convergence from a negative one-step mean. |
| `PoissonInput.lean` | For exponential gaps and independent Bernoulli routing, proves output net-input means `p - 1/rate` and `1-p - 1/rate`, negative under the stated load condition; proves arrival-epoch workload convergence. Requires positive source rate. |
| `SourceArrivals.lean` | Constructs independent source arrival sequences; proves increasing, nonnegative, locally finite paths with average gap `1/rate`, and simultaneous first-level output drift and coupling. |
| `FifoRate.lean` | A unit-work FIFO queue with long-run average arrival gap greater than one preserves that average gap in departures. Such a gap also implies negative forward net-input drift. No arrival independence is assumed. |
| `RoutingRate.lean` | Positive limiting routing frequency implies an infinite port stream and divides the mean gap by that frequency; connects real selected arrivals to the top-padded routing definition. |
| `MergeRate.lean` | Chronological merging adds long-run arrival rates even for dependent streams; proves agreement between real and top-padded merges. |
| `RoutingInput.lean` | Constructs independent two-sided local routing sequences for all switches and proves their simultaneous limiting routing frequencies. |
| `RatePropagation.lean` | Connects routing, FIFO, and merging to the existing butterfly event streams. For positive source rate and `0 < p < 1`, proves uniform aggregate arrival rate at every level and negative forward net-input drift at every output queue. Does not assert a stationary continuous-time network. |
| `TwoSidedFifo.lean` | Constructs all-time FIFO departures from the infinite past. Proves the FIFO recurrence, minimality, real-time and label covariance, exact agreement with finite-lookback Lindley queues, backward rate preservation, and preservation of backward stability for unit FIFO tandems. |
| `StationaryDisplacement.lean` | Stationary arrival intensity is preserved by finite duration-dependent time displacements, without requiring finite mean duration or independent marks. This does not assert Poisson departures. |
| `StationaryFifo.lean` | Constructs FIFO duration-marked packets, a real-time stationary population finite almost surely, and finite stationary tandems from a supplied shift-covariant stationary arrival input with backward drift. Intermediate stationary queue laws are derived. |
| `TwoSidedMerge.lean` | Constructs a regular chronological merge of bilateral streams with a bijection retaining every labeled event. Proves the sum identity and measurability/stationarity of the merged counting measure. The measurable shift-covariant enumeration is supplied by `MeasurableMerge.lean`. |
| `StationaryRouting.lean` | Input-dependent integer shifts of fresh iid local routing sequences preserve their product law. The label shifts may depend on upstream traffic, but not those fresh marks. |

All development modules are imported by `ButterflyQueues.lean` and checked by
`lake build`. Proofs use Lean's standard foundational axioms (`propext`,
`Classical.choice`, and `Quot.sound`); no `sorry` or project-specific axioms are
used in the development modules.

## Important modeling conventions

- A dimension-d butterfly has d+1 vertex levels and d service stages.
- There are two independent service resources at each switch, one per output arc.
  Here independent resources means separate servers, not statistical independence
  of the queueing processes.
- At a switch, merge its two incoming streams chronologically, apply routing
  mark k to local arrival k, and then enqueue on the selected output.
- Coupled systems share the routing-mark sequence at each switch. Marks are
  not attached to fixed packet identities across the network.
- Missing events are represented by a top time value where needed.
- Stationary means concern distributions of full processes under time shifts.
  They do not mean that the realized queue sizes become constant.

## Remaining end-to-end obligations

1. Connect the exponential-renewal source to the independent-Poisson interval
   count characterization. Its real-time stationary law is already constructed.
2. Connect the concrete stationary-layer construction to complete network
   packet/cut accounting and the earlier selected-event FIFO definitions.
   `ConcreteInitialLayer.lean` now initializes the indexed measure-preserving
   input from the equilibrium source law and constructs every service layer.
   The extension preserves the upstream law and proves old/new outputs jointly
   stationary. A single full-network marked-packet/population interface still
   needs to be assembled for the eventual expectation comparison.
3. Complete identification with the existing selected-event FIFO and finite
   initially empty network definitions. The new indexed first-level departures
   represent the existing stationary marked departure measures exactly.
4. Prove Walrand-style network stability: convergence to the same stationary
   law from every admissible initial distribution. Negative backward drift and
   regular finite-depth remote-past constructions are now proved for positive
   source rate and 0 < p < 1. These do not alone establish full network
   convergence or finite stationary mean queue size.
5. Connect the boundary constructors to the final queue-population comparison
   when that interface is assembled. The stationary output laws themselves now
   include zero source rate and deterministic routing, with empty unused ports.
6. Prove the unit-work PS equilibrium and Poisson-output results, butterfly
   ancestry/independence, and the consecutive-level decomposition.
7. Connect packet-presence accounting, the expected level-delay increment
   bound, Little's law, and symmetry to obtain the final queue-size bound.

The related open problem involving product form is outside this theorem.

## Real-time source construction checkpoint

`CycleStationarity.lean` proves real-time invariance of normalized cycle
occupation laws. `BilateralRenewal.lean` and `EquilibriumExponential.lean`
instantiate this with bilateral exponential gaps, including local finiteness
and the empty source at rate zero. `ExponentialOrigin.lean`,
`PoissonOriginCalibration.lean`, `IIDSplit.lean`, and
`ExponentialSourceFactorization.lean` identify the origin age, residual wait,
and all remaining gaps as independent exponential variables. The traditional
independent-Poisson interval-count characterization is still to be proved.
`StationarySources.lean` constructs independent sources with jointly invariant
laws. `StationarySourceRouting.lean` proves preservation under a measurable
count-based routing-mark shift; identifying this shift with a canonical
integer enumeration and proving its flow cocycle remain separate obligations.

`StationaryFirstLevel.lean` constructs the equilibrium probability law of
both output packet streams marked with remote-past FIFO durations, proves
real-time shift invariance, and derives negative backward drift and the
nonnegative Lindley workload recurrence from the target load condition.
This recurrence uses aggregate arrivals, assigning zero work to arrivals
routed to the other port. The almost-sure regular departure representation and its rate properties
are now transferred through cycle occupation in `FirstLevelDepartureStreams.lean`.
Identification with the earlier selected-event FIFO implementation and the
complete joint stationary butterfly law remain open.
These new modules advance the obligations listed above; they do not yet
establish the final stationary butterfly queue-size theorem.
## Downstream merge and routing checkpoint

`MeasurableMerge.lean` supplies a chronological merge anchored at the left
input's label zero. The event-rank formula uses finite interval cardinalities,
so both its integer labels and real-valued event times are measurable. Each
incoming event occurs exactly once, including coincident events. Translating
the two inputs and separately shifting their integer labels gives one integer
shift of the merged enumeration; its offset is proved measurable. This closes
the enumeration obligations for merging regular bilateral input streams.

`StationaryFirstMerge.lean` constructs independent first-level marked switch
configurations, maps the marks to actual departure epochs, and connects the
straight and vertical predecessors at a specified butterfly stage. It proves
joint real-time stationarity of all resulting merged second-level input point
measures. No Poisson or independence assumption about FIFO departures is used.

`StationaryButterflyStep.lean` composes regular upstream output streams with
the butterfly predecessor topology, the measurable chronological merge, and
fresh independent routing marks in local merged-arrival order. It constructs
remote-past workloads and duration-marked packet streams, proves their
measurability, time-shift covariance and joint stationary probability law, and
proves that routing partitions the merged arrival counting measure exactly.
The workload recurrence is proved under an explicit negative backward-drift
hypothesis; stationarity of a totalized workload formula alone is not a proof
that the resulting queue is a valid stable FIFO queue.

For positive source rate and 0 < p < 1, the regular departure enumerations
and downstream drift obligations are now supplied by the modules below.
The final joint stationary-law assembly, selected-event FIFO identification,
boundary routing cases, independent-Poisson interval-count characterization,
and final queue-size bound remain unfinished.

## Indexed departures and backward-rate closure

- `BackwardWorkloadRate.lean`: negative limiting backward net input implies
  sublinear workload in the past, without a finite expected workload premise.
- `BilateralRates.lean`: fixed integer changes of label origin preserve rates.
- `BilateralSelection.lean`: measurable bilateral selection, chronological
  order, surjectivity onto selected labels, and exact counting-measure identity.
- `RoutedFifo.lean`: aggregate-arrival workloads with zero work on the other
  port, departure monotonicity and unit separation, backward rate preservation,
  measurable selected departures, and regular output stream construction.
- `FirstLevelDepartureStreams.lean`: concrete first-level strong laws and
  regular indexed departures representing the existing stationary departure
  measures exactly, including the cycle-occupation sampling law.
- `BackwardMergeRate.lean`: backward rates add under the actual chronological
  merge; dependence and coincident arrivals are allowed.
- `DownstreamDrift.lean`: fresh routing strong laws and upstream output rates
  derive negative downstream drift from the target load condition. Also proves
  regular downstream outputs, equality with the existing marked output measures,
  and preservation of the required port rates. No Poisson FIFO output premise.
- `RatedButterfly.lean`: repeatedly composes these operations along butterfly
  stages and proves negative backward drift at every extension.
- `BilateralButterflyConstruction.lean`: a concrete probability law of
  stationary first-level samples and independent downstream routing marks,
  with almost-sure existence of the finite-depth regular construction and its
  proved drift. Maps its initial configurations to the previously constructed
  independent stationary first-level law.

These rate/representation closure results currently require rate > 0 and
0 < p < 1. They establish pathwise construction and backward stability; the
concrete initial indexed real-time flow and convergence claims remain
separate. The general stationary extension is now supplied below.


## Stationary layer extension

`SelectionRelabel.lean` proves that changing the local arrival label origin
induces a measurable integer change of origin in each selected output stream.
The shifts preserve recurrent marks and satisfy the composition rule.
`RoutedDepartureCovariance.lean` transfers this identity to actual indexed
FIFO departures, simultaneously for all real-time shifts on an almost-sure
set of paths.

`FullMeasureSubtype.lean` transfers a probability measure and its preserving
maps to a measurable full-measure subset. `SeparatedStream.lean` turns unit
separation into a regular bilateral stream. `RegularRoutedOutput.lean`
constructs a measurable, time-shift-invariant full-measure space of regular
output paths and packages it as the next `StationaryButterflyStep.Input`.
Its probability law is preserved, and the required backward-rate invariant
is derived from the upstream rates and the target load condition.

`StationaryLayerClosure.lean` bundles these inputs, laws, and rates. Its
`next` constructor and finite-stage `iterate` build downstream stationary
layers for rate > 0 and 0 < p < 1. The projection onto the upstream trajectory
preserves its law and commutes with real-time shifts. `jointLaw_stationary`
proves stationarity of the old and new output configurations together; this
is a joint-law statement, not an inference from stationary marginals.

The initial `Layer` is now supplied by `ConcreteInitialLayer.lean` below.
The final queue-size theorem remains unfinished.


## Concrete initial stationary layer

`CanonicalDeparture.lean` constructs a measurable canonical enumeration of a
unit-separated departure point process. Each half-open unit interval contains
at most one departure; its occupied interval and event moment recover the
actual event. Lean proves that the resulting enumeration recovers the original
stream up to one integer relabeling, preserves its counting measure and
backward rate, and transforms correctly under real-time translation.

`ConcreteInitialLayer.lean` applies this construction to the existing first-level
stationary departure measures. The encoded law is proved to be the image of the
concrete exponential-gap/Bernoulli cycle-occupation sampling law. Canonical
re-enumeration of translated point measures gives a measurable, law-preserving
real-time shift with measurable label offsets. Restricting to the proved
full-measure space of unit-separated paths supplies an actual
`StationaryLayerClosure.Layer`, including its probability law and rate invariant.
No supplied initial stationary-layer hypothesis remains in this constructor.

`serviceLayer` extends that concrete layer along the appropriate butterfly
stage prefix. `serviceLayer_stationary` proves stationary output configuration
laws at every service level. These results require positive source rate,
0 < p < 1, and the target load condition. They do not yet prove Walrand-style
convergence, the independent-Poisson interval-count characterization, or the
final expected queue-size bound.


## Zero-arrival and deterministic-routing cases

`BoundaryInputs.lean` generalizes first-level regular departure representations
so only the port being enumerated needs positive probability. At p = 0 or 1,
it proves all routing marks equal the active port almost surely and the
inactive marked process is empty. The load condition reduces to rate < 1.

`CanonicalStationaryFamily.lean` provides a general canonical indexed family
constructor from a stationary point-process law and concrete separated-stream
representations. Its observed point-process law is proved equal to the original
law. This avoids introducing dummy events for zero-probability ports.

`BoundaryFifoFamily.lean` initializes the active family from the concrete
first-level endpoint law and extends along the active port's address
permutation. At p = 0 this is the same address; at p = 1 it flips the stage bit.
Each next output is the actual remote-past unit FIFO departure sequence and
satisfies its FIFO recurrence. Probability, real-time covariance, backward
rates, and negative backward drift are derived. Iteration constructs all
service levels when 0 < rate < 1. No second incoming traffic stream is added.

`StationaryBoundaryNetwork.lean` packages explicit empty ports as zero point
measures and proves their laws are Dirac masses at zero. At rate zero it
constructs the all-empty stationary network; the original independent source
law is also proved to be the all-empty Dirac law. Empty packet records have
zero population and expected population at every time. The target expression
is zero at rate zero and reduces to rate/(1-rate) at either routing endpoint.

Its `network` constructor combines the zero, deterministic, and interior
cases under the original strict load condition, with a probability law and
real-time stationarity proved at every service level. `network_zero`,
`network_p_zero`, and `network_p_one` identify the chosen branches. The critical
endpoint rate = 1 is explicitly excluded by the strict load condition.
These constructions do not assert Walrand-style convergence or complete the
remaining expected queue-size bound for positive rates.

Finite-initial-state convergence groundwork:
`FifoInitialState.lean` defines unit FIFO departures with an arbitrary finite
initial clearance time. Negative forward drift implies eventual exact coupling
for any two clearances. Different finite arrival prefixes are also forgotten
when their aligned common tail has mean interarrival time greater than one.
Restart, rate preservation, and measurability are proved.

`FinitePastCoupling.lean` proves exact finite-lookback coupling to the Loynes
workload, uniformly over bounded nonnegative initial workloads. A single
lookback suffices for finitely many queues and observation labels. For
measurable random inputs this yields joint convergence in distribution of the
finite workload vector, allowing dependent inputs and initial workloads.
These are fixed-input queue results. Propagating finite initial packet effects
through downstream merges and routing, and obtaining real-time full-network
convergence independent of every admissible finite initial state, remain open
formalization steps. No full Walrand stability theorem is asserted here.

## Downstream finite-state coupling

`TailCoupling.lean` proves that chronological merging preserves equality after
finite, possibly different arrival prefixes. Routing by local arrival order
preserves the aligned tails with the appropriate per-port count offsets.
A canonical alignment is measurable from upstream streams. Shifting fresh
bilateral iid routing marks by this alignment preserves their joint product
law and independence from upstream input. This is a new coupling for stability;
it does not assert that unshifted routing marks synchronize different counts.

`DownstreamCoupling.lean` represents initially queued packets by finite,
ordered departure prefixes and a finite clearance time. Empty and busy states
(with arbitrary finite waiting count and residual service) have explicit
constructors. New arrivals use the actual unit FIFO recurrence. The coupled
network recursively follows the butterfly's straight and flipped predecessors.
For 0 < p < 1 and mean gap > max(p,1-p), `network_good` proves common arrival
tails at every level and preserves the forward rate, including the effects
of initial packets on downstream traffic.

`QueueStateCoupling.lean` passes from event tails to real-time unfinished work.
`networkWorkload_eventually_eq` proves that one finite real time suffices for
exact workload equality at every queue in the finite network. Workload is
measurable and finite for positive forward arrival-gap limits. The conditional
`network_convergence_of_stationary_comparison` derives joint convergence in
distribution along arbitrary real times tending to infinity, given a
measurable comparator with the specified stationary joint workload law.

The full Walrand stability theorem remains unfinished. In particular, the
concrete two-sided stationary construction must still be identified with this
finite-initial-state comparator, and its full joint workload law must be
verified under the successive routing relabelings. These are explicit missing
connections; the conditional convergence theorem does not discharge them.
The convergence arguments for p = 0, p = 1, and zero arrival rate also remain
to be connected to the previously constructed stationary boundary laws.

`BilateralQueueRestriction.lean` proves that cutting any all-time FIFO
trajectory at an arrival label gives exactly the finite-clearance FIFO
recurrence, with clearance max(0, previous departure). Its `bilateralInitial`
record retains a finite interval of initially queued jobs' departure times;
`bilateral_output_restriction` identifies the entire future output, including
that prefix, with the all-time output. The Loynes construction is a corollary.

`RoutedFifoRecursion.lean` proves that no selected mark lies between consecutive
bilateral port indices. It then derives the exact unit FIFO recurrence on the
selected port arrivals from the aggregate routed-work construction, including
arbitrarily many intervening arrivals to the other port. Its restriction
theorem applies the finite-clearance representation directly to these concrete
routed stationary outputs. Selecting measurable time-zero cuts, identifying
all downstream restrictions jointly, and closing the stationary comparison
law are still required for the unconditional Walrand theorem.

`StreamTimeCut.lean` constructs measurable first-event-after-time labels for
regular bilateral streams, and derives a finite `initialAtZero` state from
an all-time FIFO trajectory. No initial length or clearance bound is assumed.
Its future output is proved equal to the positive-time all-time output.

`StationaryWorkloadLaw.lean` defines all-time unfinished work, proves its
finiteness and measurability, and derives a stationary joint workload law from
a common measure-preserving time shift. It also proves exact equality between
the time-zero finite-clearance workload and the all-time workload at every
nonnegative real time. The remaining connections above are therefore now
partly discharged locally; the full butterfly joint-law identification and
boundary convergence remain unfinished.

`StationaryQueueWorkload.lean` instantiates the joint-workload stationarity
result for the existing concrete downstream extension on its probability-one
sample space. Selected arrival and departure labels have the same covariance
offset, so the workload vector of all output queues in that extension has the
same law at every real time. This discharges the local downstream workload-law
obligation, but does not yet identify one joint comparator containing the
first service level and every downstream level with the coupled finite-state
network. That global connection, boundary convergence, and the final queue-size
bound remain unfinished.

## One joint stationary workload process

`MarkedWorkload.lean` reconstructs workload measurably from a marked packet
configuration, using an essential supremum of the scheduled completion times
of already-arrived packets. Translation covariance is proved. For the concrete
first-level packet records this observable is identified with the actual
routed FIFO workload, and its finiteness is derived almost surely from the
source drift, routing densities, and unbounded future arrivals.

`RetainedInitialLayer.lean` retains the first-level marked configurations
alongside their canonical departure arrays. Their joint law, not a product
of their separate laws, is constructed from the original source law. Its
real-time shift preserves that joint law; its departure-array marginal is
exactly the earlier concrete initial-layer law. The resulting layer retains
source packet information and has the established probability and rate
properties. All first-level workloads at time zero are finite almost surely.

`JointStationaryNetwork.lean` retains every earlier workload level while
extending along the actual butterfly stage sequence. For positive dimension,
positive rate, and 0 < p < 1 under the strict load condition, `network`
constructs all service levels on one nested probability space. The checked
`network_length` identifies the number of retained service levels with the
dimension. `trajectoryLaw_stationary` proves real-time stationarity of the
entire joint workload trajectory, including the first source level. Workloads
are finite almost surely at every fixed observation time (`ae_state_finite`).
The unused history coordinates are zero. The finite real workload vector has
a probability law `stationaryLaw`; `snapshot_law` identifies the same joint
law at every real time. No initial-state parameter enters this law.

The full Walrand convergence theorem is still NOT asserted. The new
`convergence_of_eventual_coupling` discharges the stationary-law premise using
this assembled process, but explicitly requires eventual coupling of the
process being compared. Connecting the earlier finite-start butterfly
construction to this process still requires a law-correct coupling with the
right local routing labels and verification of the restricted downstream
merge representations. Boundary convergence (zero rate and deterministic
routing) is also unfinished. The existence of the joint stationary process
is not used as a substitute for those convergence proofs.

## Routing-law-preserving finite-start stability (interior parameters)

`BilateralMergeRestriction.lean` proves that cutting the bilateral chronological
merge after any real time is exactly the natural-number chronological merge
of the two cut input streams. The argument retains multiplicities and ties.
`RoutedQueueRestriction.lean` identifies the corresponding selected routing
indices, finite initial departure prefix, and real-time workload at each port.

`SourceRoutingFactorization.lean` proves the product-law factorization of the
actual equilibrium gap/phase sample and the iid Bernoulli marks, for a whole
first-level source family. `AdaptiveRoutingLaw.lean` proves that measurable
upstream-dependent shifts preserve the joint history/routing product law,
including after restriction to a probability-one regularity event.
`FullMeasurePullback.lean` transports these full-measure sample spaces without
changing their probability laws. `StationaryCouplingRouting.lean` specializes
the routing-law statements to the existing stationary extensions.

`StationaryCouplingBase.lean` constructs a common first-level sample carrying
both the stationary reference and correctly distributed finite-protocol source
and routing data. `FiniteStationaryCoupling.lean` constructs the finite-start
FIFO butterfly alongside the actual assembled stationary process. Initial jobs
are retained as finite output prefixes; local routing marks are shifted using
upstream-measurable arrival-tail alignments. At each extension the observed
noise/history law is exactly the previous law times a fresh iid routing family.
`network_reference` identifies its reference with `JointStationaryNetwork.network`.
The finite protocol snapshot law is identified with its prescribed noise law,
not just a marginal on an unspecified comparison space.

`FiniteQueueMeasurability.lean` proves measurability of the finite queue, merge,
and selected-arrival constructions. `FirstLevelSourceRegularity.lean` derives
the forward source rates and the regularity needed at the origin.
`QueueCouplingStep.lean` proves departure-tail coupling and real-time workload
synchronization against one concrete bilateral routed FIFO queue.
`FiniteStationaryCouplingProperties.lean` propagates this property through each
butterfly level, including the joint routing-law and rate invariants.
`FirstLevelCoupling.lean` closes the concrete source case and proves
`network_matches`: almost surely, all workload coordinates agree with the
stationary reference after one finite time.

`ButterflyStability.lean` proves `protocol_continuous_tendstoInDistribution`:
for d > 0, rate > 0, 0 < p < 1, and rate * max(p,1-p) < 1, the entire workload
vector under the finite protocol's source/routing product law converges as
real time tends to infinity to the constructed stationary law. The initial
configuration is an arbitrary fixed family of finite queues, with finite
clearance times and finite initial departure prefixes. Empty and finite busy
unit-work FIFO states are covered by the `InitialQueue` constructors. The limit
law has no initial-configuration parameter. No supplied stationary-comparison,
matching-input, coupling, or convergence hypothesis remains in this theorem.
The analogous theorem along every sequence of times tending to infinity is
`protocol_tendstoInDistribution`.

This completes the routing-law-preserving comparison and convergence result
for fixed finite initial configurations and interior parameters. The extension
to arbitrary distributions on finite initial configurations has not yet been
formalized. At that checkpoint, convergence for zero arrival rate, deterministic routing p = 0 or
p = 1, and the zero-dimensional case is also not included in these theorems.
Thus the full parameter-uniform Walrand statement is not yet claimed. Earlier
README notes describing the interior comparison as unfinished are superseded
by this section; the final expected queue-size bound remains unfinished.

RandomFiniteCoupling.protocol_continuous_tendstoInDistribution allows any probability law on finite initial queue configurations, independent of future source and routing randomness. It requires no moment bound and has the same stationary target for every initial law. RandomInitialQueue supplies the measurable configuration encoding. FiniteArrivalPrefix proves measurability, monotonicity, eventual tail equivalence, and rate preservation for inserting finitely many initial departures into an unbounded arrival stream. The boundary convergence results were unfinished at that checkpoint; the section below supersedes that status.

## Walrand stability: all admissible parameters

`WalrandStability.lean` now assembles continuous-time convergence of the joint
FIFO queue workload vector for every dimension d, nonnegative arrival rate,
and routing probability p in [0,1], under rate * max(p,1-p) < 1.
The initial law may be any probability distribution on finite initial queue
configurations, independent of future arrivals and routing. No moment bound
or uniform bound on the initial number of packets is required.

The main result is `WalrandStability.continuous_tendstoInDistribution`.
`WalrandStability.reference` and `WalrandStability.stationaryLaw` have no
initial-law argument. `invariant_law` proves that this law is stationary, and
`network_initial_law` verifies that the finite-start protocol has the requested
initial distribution. The network constructors discharge the coupling and
stationarity arguments; neither is a hypothesis of the final theorem.

For positive arrival rate and 0 < p < 1, the construction uses the existing
random finite-state coupling. For p = 0 or p = 1, `BoundaryProtocol.lean`
constructs deterministic routing along the actual butterfly edges. Initially
occupied inactive output queues are retained: their finite departure streams
are merged into the downstream active arrivals. `ae_matches` proves eventual
exact agreement of the whole workload vector with the stationary comparator.
`BoundarySnapshot.trajectory_law_stationary` proves stationarity of the joint
trajectory law, and `BoundaryProtocol.ae_reference_finite` verifies finite
stationary queue workloads. The endpoint load condition reduces to rate < 1.

For zero arrival rate, `FiniteTraffic.lean` gives finite arrival streams,
chronological merging, routing by local arrival index, and unit-service FIFO
recursions on the butterfly. Every finite initial configuration drains after
finite time on every routing realization. Its convergence theorem allows even
arbitrary joint laws of finite initial states and routing marks. The uniform
construction uses independent Bernoulli routing marks. The earlier
`StationaryBoundaryNetwork.zero_sources_empty` result identifies zero-rate
Poisson sources with empty external input. The zero-dimensional case has an
empty workload vector and is handled separately.

This completes the stability milestone for the workload state. It does not
yet establish the final stationary expected queue-size bound: the PS analysis,
expectation comparisons, and assembly of that bound remain separate work.
## Quasi-reversible queues: reusable interface and current proof boundary

The new interface is discipline independent. `QuasiReversibleNode.Queue`
records a stationary queue process with an abstract state, population
observable, and Poisson arrival point process. `CertifiedQueue` additionally
requires the state/past-departure independence property and a Poisson-output
certificate. `quasi_reversible_at` transports the independence assertions to
every deterministic time cut. Expected population bounds are separate
`MeanBound` results. No PS or unit-service hypothesis appears in this interface.

`PoissonDeparture.IsPoisson` specifies the full joint count laws on arbitrary
finite families of disjoint measurable sets of finite Lebesgue measure. In
particular it includes independent increments, not only a departure rate or a
single count marginal. `poisson_departures_of_time_reversal` proves that a
measure-preserving path reversal exchanging arrivals and reflected departures
transfers this Poisson process law with the same rate.
`quasi_reversible_of_time_reversal` proves state/past-output independence from
causality and the same reversal representation.
`QuasiReversibleNode.certify_from_reversed_model` permits a different reversed
state space and discipline; self-reversibility is not required by the interface.
These are conditional reversal theorems: the reversal representation must still
be proved for each concrete queue.

`PSResidualState.lean` defines finite residual-work states and a candidate law
for stable load rho < 1. It proves normalization, geometric population masses,
finite mean rho/(1-rho), integrability, and invariance of the candidate law under
residual reflection r -> 1-r. Reflection invariance of a one-time state law is
not stationarity or reversibility of the queue process.

`SymmetricService.lean` describes normalized service shares whose weights also
specify arrival insertion positions. Both PS and LCFS with preemptive resume
have checked instances. Its theorems prove work conservation between events,
reflection of the deterministic flow and insertion boundary, and equality of
the arrival and departure boundary-current measures under the candidate law.
These local identities do not yet establish invariance of the full path law.
The same geometric equilibrium law for these standard symmetric queues is
consistent with Denisov and Sapozhnikov, "On the distribution of the number of
customers in the symmetric M/G/1 queue":
https://www.math.uni-leipzig.de/~sapozhnikov/DenisovSapozhnikov.pdf

`ServiceDisciplineConversion.lean` generalizes the first-level FIFO conversion
comparison to any feasible unit-work service traces. A replacement discipline
can reuse the whole downstream departure/arrival comparison, rather than
reproving a PS-specific dominance result. This remains separate from the
stochastic queue-law interface and requires the concrete implementation to
supply its service traces.

Remaining: construct the actual stationary stochastic PS (or LCFS-PR) process
and prove that its full path law has the required reversal representation;
connect that process to the existing feasible service-trace specifications;
and connect the existing exponential-gap source representation to the new
joint-count Poisson contract. No concrete positive-rate PS or LCFS-PR
`CertifiedQueue` instance is currently claimed. The stationary PS butterfly
analysis and the final expected queue-size bound therefore remain unfinished.
## LCFS-PR stationary marked-path reversal

The first concrete path-law reversal is now constructed for LCFS-PR, using
unit-work busy-period interruption trees and two-sided independent busy/idle
cycles. PS remains a required later implementation to match the original
paper; LCFS-PR is the first case, not a replacement of that objective.

`LCFSBusyTree.packets_reversal` proves a pathwise identity for every regular
finite interruption tree, including each job's cumulative service function.
Reflecting its service-position marks swaps arrivals and departures and
complements cumulative service under reversal. `event_reversal` gives the
corresponding entire arrival/departure point-measure identity.

`LCFSOffspring.ae_finite` proves almost-sure termination of the subcritical
Poisson offspring exploration. `LCFSExplorationMoment.stop_integrable` proves
integrability of its stopping index via a truncated mean bound of 1/(1-rate).
`LCFSDecode.tree_count` checks that the decoder uses exactly that many jobs;
`tree_reflection` checks that decoding commutes with reflection. The measurable
finite-list and tree constructions are in `FiniteListSpace` and
`LCFSTreeMeasurable`, including finite job counts and lifetime support bounds.

`LCFSBusyLaw.reverseTrace_preserving` proves invariance of the whole finite
marked arrival/departure trace law, using an actual product law of Poisson
offspring counts and independent uniform service-position marks. Its duration
is positive and integrable at stable load.

`LCFSCycles` concatenates these busy periods with independent exponential
idle periods. Cycle cuts lie at idle-period midpoints, making cycle-zero
length invariant under the explicit base reversal. `CycleReversal` proves
measure preservation of the length-biased, random-phase occupation law,
including the null phase-boundary issue; no probability-level reversal
certificate is assumed.

The main assembled result is `LCFSCycles.stationary_reversal_and_output`.
For 0 < rate < 1 it proves that the constructed law of all marked job
arrival/departure intervals is a probability law, is stationary under every
real-time shift, and is preserved by time reversal with arrival/departure
exchange. `LCFSCycles.poisson_departures` then proves the full independent-
increment Poisson output assertion from the full Poisson input assertion.
The caller supplies no stationarity or path-law reversal assumption.

Precise remaining obligations: the new regenerative construction's arrival
point process has not yet been identified in Lean with the previously
constructed external Poisson source (or independently verified to satisfy
`PoissonDeparture.IsPoisson`). The input premise of `poisson_departures`
therefore remains explicit. The probability law above is on marked job
intervals; the deterministic cumulative-service reversal is proved separately,
but a measurable current residual-stack state and its causal independence
have not yet been connected to the `CertifiedQueue` interface. A complete
positive-rate LCFS-PR `CertifiedQueue`, its attachment to the butterfly, and
the PS implementation are consequently not yet claimed. The prior statement
that *all* concrete stationary path reversal was unfinished is superseded for
the marked interval law by this section; these further obligations remain.
## LCFS input identification and causal residual stacks: supporting results

`PoissonCloud` proves the probability generating functional and Laplace
functional of a Poisson number of iid marks with any probability mark law.
For a measurable set S, `count_generating_function` proves the transform
E[z^N(S)] = exp(rate * mu(S) * (z-1)), for 0 <= z <= 1.
These are proved integral identities; a separate distribution-uniqueness
argument is still needed to turn count transforms into the `IsPoisson`
joint-count certificate.

`LCFSInterruptionInput.local_cloud_preserving` identifies, by an exact
measure-preserving map, the offspring count and uniform interruption marks
for each fixed job in the existing busy-tree sample with `PoissonCloud.law`.
`local_generating_functional` transfers the generating functional to that
sample. This is a local service-position law. It does not yet identify the
chronological arrival process after adaptive tree exploration and stationary
cycle concatenation with `EquilibriumExponential.sourceLaw`.

`LCFSResidualStack` constructs a measurable finite LCFS-PR stack with the
newest job at the head, storing remaining service requirements. It proves
unit-rate work conservation (`sum_serve`), composition across arrival-free
intervals (`serve_add`), finite population bounds, preservation of the unit
residual bound, and the workload recursion at arrivals (`sum_run_succ`).
`stateAt` is a measurable function of a finite arrival history, and
`stateAt_prefix` proves that later epochs do not affect it. For any fixed
number of arrivals, `run_independent_tail` proves independence of that stack
from the entire unused iid gap sequence, for every deterministic finite
initial stack.

Still open: the adaptive exploration/source-law identification; the full
joint-count certificate for the external source; construction of the
stationary stack from the two-sided arrivals and its agreement with the
regenerative marked intervals; and independence from future input at a
fixed real observation time. Independence of unused gaps at a fixed arrival
index is not asserted to prove that last property. No concrete positive-rate
`CertifiedQueue` has been added by these supporting results.

## A causal stationary LCFS stack on the original external source

`LCFSPastReset.exists_past_empty` proves that backward negative workload
drift gives an actual zero pre-arrival workload at a finite lookback.
`stack` replays unit-job LCFS from the most recent such arrival, starting
with its single new unit job. The construction is measurable, and
`stack_past_congr` proves exact dependence only on the past arrival epochs.
`stack_recursion` proves the full residual-list LCFS recursion at successive
arrivals, and `stack_workload` identifies the sum of residuals with the
existing two-sided workload plus the new unit job. Time translation and
integer relabeling preserve the construction. Residuals are positive and at
most one.

`LCFSStationaryStack.current` extends this arrival-indexed construction to
real time. Its `Observation` retains both the original source point measure
and the full real-time residual-list trajectory. The exact theorems are:

- `law_arrival_marginal`: its source marginal is
  `EquilibriumExponential.sourceLaw`, not an assumed Poisson input law.
- `samplingLaw_map_observe`: it uses exactly the existing equilibrium
  gap/phase sampling probability measure.
- `law_stationary`: the joint source/trajectory law is preserved by every
  real-time shift.
- `joint_state_source_stationary`: joint stationarity of the current state
  and the centered source.
- `ae_anchor_stable` and `ae_sampling_stable`: the actual exponential source
  has the required backward drift at positive rate less than one.
- `ae_finite_past_representation`: almost surely every real observation time
  has a finite causal replay, so the irregular-clock fallback is not used.
- `current_at_arrival` and `current_between_arrivals`: the trajectory agrees
  with the embedded stack and its work-conserving service flow.

`LCFSServiceClock` provides deterministic bridges for the earlier busy-tree
marked paths. `position_separated` proves that direct child busy periods are
ordered and disjoint in chronological time. `rootService_during_child`
proves that the parent's service clock is frozen at exactly the sampled
interruption mark throughout the child's busy period. `total_service`
proves conservation of the total elapsed busy service; every packet has
zero service before arrival and unit service after departure by
`packet_service_endpoints`.

Important distinction: the source-based stationary stack law above has not
yet been proved equal to the earlier regenerative busy-tree marked-interval
law `LCFSCycles.pathLaw`. In particular, `law_arrival_marginal` is a theorem
about the new joint source/stack construction, not yet a proof that
`LCFSCycles.arrivalProcess` has the external source law. The adaptive
service-clock exploration law, deterministic agreement of the busy-tree
marked lifetimes with the causal stack, and transfer of reversal to that
stack remain open. The full joint-count `IsPoisson` source certificate and
fixed-real-time future-input independence are also still needed for a
concrete positive-rate `CertifiedQueue`. No such instance is claimed here.

## Common source-driven marked-path space (law equality still open)

`LCFSSourcePaths` places source-driven lifetime marks in the same space
`Measure (Real x Real)` used by `LCFSCycles.pathLaw`. For arrival label i,
`busyCount` is the first positive integer N for which
A(i) + N <= A(i+N); `departure` is A(i) + N. Completion is taken before a
simultaneous new arrival. `busyCount_spec` proves the first-clearing and
strict earlier-arrival conditions. At positive rate less than one,
`ae_busyCount_finite` and `ae_sampling_busyCount_finite` prove finite clearing
for all jobs under the existing source laws.

`run_busy_workload` proves that the finite LCFS stack started by a single
new unit job has workload n+1+A(i)-A(i+n) at every arrival before clearing.
`busy_departure_clearance` proves that draining its final workload ends at
the proposed departure epoch. `departure_nested_or_disjoint` proves that
later lifetime intervals are strictly nested or start after the earlier
interval has ended. These results do not yet supply a labelled-job proof
that every proposed departure mark is the corresponding job's removal from
the two-sided residual stack.

`law_probability` and `law_stationary` prove that these marked paths have a
stationary probability law. `law_arrival_marginal` identifies its arrivals
with `EquilibriumExponential.sourceLaw`. `jointLaw` uses the same gap/phase
sample for the marks and the previously constructed residual trajectory;
`jointLaw_path_marginal` and `jointLaw_stack_source_marginal` identify its two
marginals exactly. `jointLaw_stationary` proves their full joint stationarity.

The requested remaining target is now a well-typed equality between laws on
the same marked-path space:

    LCFSSourcePaths.law rate = LCFSCycles.pathLaw rate

for 0 < rate < 1. This equality has NOT been proved. Equal source marginals,
stationarity, nested intervals, and workload identities do not alone prove
it. The missing stochastic argument must identify adaptive chronological
busy-period exploration under the exponential source with the iid Poisson
count/uniform service-position busy-tree law, and account for the different
stationary cycle samplings. Reversal has consequently NOT been transferred
from `LCFSCycles.pathLaw` to `LCFSSourcePaths.law` by this work. The concrete
positive-rate quasi-reversible queue instance remains unfinished.

## Exact busy-cycle sampling and the first interruption law

`LCFSBusyMean.stop_mean` proves that the mean total subcritical offspring
exploration size is exactly 1/(1-rate), rather than only bounded above by
it. Each pending job needs at least one further exploration step, giving
`remaining_le_stop`. This integrable domination permits dominated
convergence in the previously proved truncated balance equation.
`duration_mean` transfers the exact mean to `LCFSBusyLaw.traceLaw`.
`roof_mean` is therefore 1/rate + 1/(1-rate), and `frequency_coe` proves that
the actual normalization in `LCFSCycles.sampleLaw` is rate*(1-rate).

There is a labeling distinction in the intended busy-tree comparison:
chronological child labels have sorted service-position marks; the existing
sampler gives children arbitrary labels and iid uniform marks. An equality
of raw trees with those two labeling conventions is not the intended
statement. `LCFSChildRelabel.packets_perm` proves that permuting a node's
children together with their marks preserves every full packet record up
to list permutation, including its entire service function.
`marked_measure_reindex` proves exact equality of the marked interval
measures. `exists_chronological_relabel` proves that an injectively marked
node can be put in chronological order without changing those records.
These theorems concern relabeling a node; a measurable full-tree parsing
law for the external source is not asserted.

`LCFSCycleSampling.window_change_cut` is a general, proved change of cycle
section for occupation measures. It moves a cut forward by a measurable
amount within its cycle. The end piece is the next cycle's beginning
piece, and base-shift measure preservation gives equality without assuming
that the new real-time process is stationary. Its concrete application
`pathLaw_from_busy_start_explicit` proves that `LCFSCycles.pathLaw` is
exactly occupation over whole busy+idle cycles, starting at each busy-period
beginning, with normalizer rate*(1-rate). Thus idle-midpoint versus
busy-period-start sampling is now resolved for the regenerative model.

`LCFSFirstInterruption.first_survival` proves the exact tail probability
exp(-rate*t) for the minimum uniform mark in a Poisson-size interruption
cloud, censored at the unit service boundary. `job_first_survival` proves
this on each fixed job's actual existing busy-tree sample.
`first_survival_eq_external_gap` identifies that survival law with the
original external exponential gap law for 0 <= t < 1.

Still NOT proved: the full adaptive chronological busy-period exploration
law under the external source. A first-interruption marginal is not the
joint conditional law needed through successive preemptions and
resumptions. The source-driven cycle decomposition must also be connected
to the iid busy/idle base law before the new change-of-cut theorem can
identify its stationary law with `LCFSCycles.pathLaw`. Consequently the
main marked-path law equality remains open, and reversal has not been
transferred to `LCFSSourcePaths.law`. No positive-rate `CertifiedQueue`
instance is claimed by these results.

## Joint conditional exponential-clock restart laws

`ExponentialRestart.residual_joint_law` proves a full random-threshold
memorylessness identity. For an arbitrary retained history law mu and a
measurable nonnegative threshold c(history), restricting mu x Exp(rate) to
survival gap >= c and subtracting c from the gap gives

    (mu.withDensity exp(-rate*c)) x Exp(rate).

Thus survival tilts the history law by its probability, and the residual
clock is independent exponential. This is equality of joint measures,
proved from the exponential density and a measure-preserving skew
translation; no conditional-independence certificate is assumed.
`conditional_joint_law` proves the normalized conditional version.
`conditional_joint_law_with_tail` additionally retains any independent
future sample, including the entire unused iid gap sequence, and proves
that its law is unchanged. `conditional_update_with_tail` allows any
measurable update of the retained history at a completion.

`LCFSClockRestart.conditional_completion_restart` specializes this identity
to the top residual service requirement and removal of the top stack job.
`serve_to_completion` proves that removal agrees with the actual LCFS flow
when stack residuals are positive. `head_tail_preserving` proves the exact
product law when exposing the first innovation of an iid sequence.
`arrival_restart` allows an arbitrary measurable update of the already
observed history, independent of that unused sequence.
`conditional_preemption_restart` proves the full normalized one-arrival
conditional law: the old state and used arrival gap are conditioned on
arrival-before-completion, while the newly exposed clock and the remaining
iid tail are independent of the updated state. `preemption_stack` checks
the corresponding LCFS push-and-residual-update rule. More general retained
histories are supported by the generic exponential restart theorem.

Scope: these are complete one-event joint conditional laws. They have NOT
yet been iterated through the random adaptive event history up to busy-period
termination. In particular, no stopping-time independence theorem for that
whole history, or equality of its parsed tree with the iid Poisson-count /
uniform-mark tree law, is claimed here. The main chronological busy-period
tree law and the stationary marked-path law equality therefore remain open;
reversal has NOT yet been transferred to the source-driven queue.

## Joint laws through finite histories and finite first-terminal histories

The preceding one-event limitation is superseded for the new operational
event-exploration model by `LCFSEventIteration`. Its sample retains a history,
an entire iid future exponential sequence, and the current residual clock.
The history type and measurable updates are arbitrary, so the history can
retain all past observations, rather than only the current residual stack.
The threshold must be a nonnegative measurable function of that history.

`step_factorization` proves the exact subprobability law for either event:
arrival-before-completion or completion-before-arrival. Unlike conditioning
each branch separately, this theorem retains the probability of the branch.
`finite_history_joint_law` proves by induction the factorization after every
finite prescribed event word. `finite_history_conditional_joint_law` proves
its normalized conditional version. In both cases, all conditioning bias
is in the history marginal; the residual exponential and unused iid tail
retain their product law independent of that history.

`stoppedBranch` restricts to nonterminal histories before every event and
to a terminal history at the end. `stopped_joint_law` sums these measures
over all possible finite event words and proves the same product law,
without assuming a deterministic event count or a stopping-independence
certificate. `stopped_conditional_joint_law` gives the normalized identity.
This stopped law is defined as the sum of finite terminating branches;
its total mass and identification with a separately defined stopped path
observable are not asserted by the factorization theorem.

`Queue.History` is a concrete LCFS history containing the residual list,
current real time, and every observed arrival/completion epoch (stored in
reverse order). Its completion update pops the top job and advances time
by its residual work; its arrival update runs service for the used gap,
pushes a unit job, and advances time by that gap. Its terminal set is the
empty stack. `Queue.busy_history_conditional_restart` instantiates the
stopped factorization from one unit job arriving to an empty queue at time
zero. All these operations and the terminal event are measurable.

Remaining: prove that the finite-branch stopped exploration has total mass
one in the stable regime and identify it with the earlier source-driven
arrival/stack construction; define and verify the tree parser on its
retained event histories; and prove that the parsed tree has the iid
Poisson-count/uniform-mark law (with chronological child relabeling handled
as above). The existing cycle-sampling theorems can then transfer that
busy-period identity to stationary marked paths. Neither this tree-law
identity nor reversal transfer is claimed to be complete.

## Almost-sure chronological termination and source-duration agreement

`LCFSTermination` defines a deterministic event explorer `next` on the same
history, residual-clock, and unused-tail sample space as `LCFSEventIteration`.
It follows the arrival/completion branch and is absorbing at an empty stack.
An auxiliary arrival counter is proved to project to that same explorer.

For any nonnegative input gaps, `terminates_of_clearing_bound` proves finite
termination if some subsequent arrival number N occurs at time at least N.
The proof preserves the exact workload-plus-time balance, the identity of
all unused gaps, the next arrival deadline, and positivity of residuals.
There can be fewer than N further arrivals, and the natural-valued rank
2*(N-1-arrivals)+current_population decreases at every nonterminal event.
No termination premise or finite event-count certificate is supplied.

`ae_tail_clearing` derives the needed finite arrival bound from the iid
exponential negative-drift law for 0 < rate < 1. `ae_terminates` then proves
almost-sure finite return to the empty stack under the actual initial
source law, starting with one unit job at time zero.
`returnIndex` is the measurable first terminating event index;
`returnedLaw` is the pushforward by the actual stopped deterministic
explorer. `returnedLaw_probability` and `returnedLaw_ae_done` prove that it
is a probability law supported on completed histories in the stable regime.
This construction does not renormalize a potentially defective terminating
branch measure to obtain that conclusion.

`sourceSample_preserving` identifies the explorer's entire original gap
sample exactly with the earlier bilateral exponential source's future gaps.
`terminal_time_eq_source` proves pathwise that every terminating explorer
history ends at the first-clearing departure epoch used in
`LCFSSourcePaths`. `returnedLaw_from_source` transports the actual stopped
sample law from those original source gaps, and `returned_duration_law`
proves equality of the full busy-period duration distributions, not just
their means. This is agreement of driving gaps and busy-period completion
time; equality of every packet's lifetime has not been inferred from it.

`BinaryStoppedProcess` now proves a reusable measurable first-return
partition theorem. Its finite binary event domains are pairwise disjoint,
and almost-sure termination makes their union have full measure. The sum
of branch pushforwards therefore equals the actual stopped pushforward.
`LCFSStoppedLaw.stoppedLaw_eq_returnedLaw` applies this to the concrete
LCFS explorer for `0 < rate < 1`. Both the stopped branch sum and its
history marginal are probability measures. `returned_joint_law` transfers
the complete history/unused-tail/residual-exponential factorization to
the actual stopping map; `returned_history_marginal` identifies its history
distribution without conditioning or renormalizing a defective law.

`LCFSProtectedStack` proves that younger work protects an arbitrary older
residual suffix until the younger prefix drains. `busy_run_append`
identifies every pre-departure arrival-epoch evolution of a packet's busy
block independently of older jobs. `LCFSPastReset.stack_run` connects
finite evolution to the actual two-sided causal stack.
`stationary_busy_decomposition` and `stationary_busy_clearance` then prove
the corresponding decomposition and exact clearance in that causal stack,
for every packet index satisfying the stated forward-clearing assumption.
At its proposed departure epoch, the complete younger block has drained
and the older residual jobs are exactly unchanged.

`LCFSPacketParser` now gives a measurable LIFO parser for the actual
reverse-chronological event history. Arrivals receive consecutive local
arrival-index identities; completions record the top pending identity
together with its arrival and departure epochs. `allocated_parse` and
`identities_nodup` prove that each identity occurs exactly once, pending
or completed. `source_consistent` matches the parser's pending stack
length to the concrete residual stack throughout the event exploration.
`returned_source_all_packets` proves that every arrival has exactly one
completed record at termination. `source_faithful_arrivals` identifies all
recorded arrival epochs with the original source epochs for their indices.

`LCFSPacketLifetime.returned_source_lifetimes` proves full packet-lifetime
agreement within the stopped busy period: the completed records are a
permutation of the source-indexed `(identity, arrival, departure)` records,
where each departure is the first-clearing departure from `LCFSSourcePaths`.
The proof maintains residual prefix-work identities and strict failure of
all earlier clearing candidates for each pending packet, then identifies
its first clearing candidate when that packet completes.
`returned_count_eq_busyCount` also identifies the complete packet count.
`returned_marked_eq_source` proves pathwise equality of the full busy-period
marked packet measures, and `packetLaw_from_source` transfers their joint
distribution under the actual exponential source. `packet_restart_joint_law`
proves independence of that complete marked measure from the unused iid
input tail and residual exponential gap at busy-period completion.

`LCFSTreeParser` constructs a measurable finite tree parser from the
reverse-chronological event history. Pending frames retain the birth mark
in their parent, elapsed own service, and completed child trees. An
arrival advances only the active parent's own-service clock; completing
a child attaches that child tree without advancing its parent's clock.
Children are retained in reverse completion order, with marks attached.

`LCFSTreeClock.source_matches` proves that every pending frame's elapsed
own service equals one minus the corresponding actual residual job's
remaining work, throughout the concrete source-driven exploration.
`interruption_mark_exact` proves that clipping is inactive at a genuine
preemption and that the mark is the actual elapsed own service, below one.
`LCFSParsedTree.returned_single_tree` proves that the stopped explorer
produces exactly one complete tree, with count equal to the source busy
count. The proof conserves total job count across the partial forest.
`count_law_from_source` identifies the tree-count distribution with that
of the source first-clearing busy count. `restart_joint_law` establishes
joint independence of the entire parsed tree from the unused exponential
input at busy-period completion. These are statements about the actual
parsed tree, without assuming a Poisson/uniform tree-law identification.

`PoissonCloudMecke.mecke` proves the full nonnegative finite-cloud Mecke
identity for a Poisson number of independent marks, on any measurable
mark space with a probability law. A test function may depend jointly on
the selected mark, remaining count, and complete remaining mark sequence.
Removing a selected coordinate swaps it to the head and retains all the
other coordinates with relabeled indices. The proof uses explicit iid
coordinate selection, Poisson size bias, and Tonelli; it assumes no
integrability or positive rate. This supplies a finite-cloud joint measure
identity for the remaining interruption-law argument.

Remaining: prove agreement of the assembled tree's full packet records
with the already certified packet-lifetime parser, and identify the joint
law of interruptions along each packet's own service through successive
preemptions and resumptions with the Poisson/uniform cloud construction.
Chronological child ordering differs from arbitrary independent uniform
labels; the comparison must respect child relabeling. The full parsed
Poisson-count/uniform-mark law, equality with the existing regenerative
stationary construction, and reversal transfer are NOT yet proved.

The autonomous completion effort now includes `PoissonPattern`, an
explicit finite-pattern Janossy law for finite mark measures.
`encoded_cloud_law` identifies the complete used-mark list of the existing
Poisson-count/iid-mark sampler with this law. `restrict_inside` proves an
exact measure identity: restricting every used mark to a measurable region
gives the pattern law for the restricted mark measure, multiplied by the
exponential avoidance mass of the complementary region. Unused infinite
iid coordinates are discarded before making this assertion, so no false
claim is made that unused coordinates have the truncated mark law.

`PoissonFirstKernel.first_point_kernel` combines that restriction theorem
with the full Mecke identity. For a uniform cloud on the unit service
interval, it identifies jointly a selected strictly earliest mark and all
remaining marks, with density factor `rate * exp (-rate * x)` and remaining
pattern measure restricted to marks strictly greater than `x`. The left
side is a sum over candidate earliest points; connecting this to the
literal chronological minimum and to successive source-driven own-service
restarts remains part of the active completion effort. The full concrete
LCFS-PR quasi-reversibility theorem is not yet complete.

`PoissonMinimum` now closes the minimum-selection semantics gap.
`remaining_above_iff` proves that swapping out a selected coordinate and
retaining the other used coordinates tests precisely that all the other
marks are later. A measurable `minIndex` selects a genuine earliest used
mark. `selectedSum_eq_firstObservation` proves that for injective marks
the candidate sum is exactly evaluation at this selected minimum and
its complete remaining pattern. Uniform iid marks are almost surely
injective, yielding `chronological_first_kernel`, the literal chronological
minimum/remaining-pattern law. `firstDatum_value` identifies this minimum
with the earlier `LCFSFirstInterruption.observe` clock.

`PoissonPatternNormalize.law_normalize` and `law_as_cloud` identify the
finite-pattern law for any nonzero finite mark measure with a Poisson
number of iid marks from its normalization, at rate multiplied by total
mark mass. `count_law` proves the exact Poisson count distribution.
`law_probability_all` includes the zero mark-measure case, and
`law_zero_marks` / `law_zero_rate` identify the corresponding empty-pattern
laws. These results support the remaining service interval of a parent
after a child completes. The next bridge is the parent-resumption kernel
and its use in identifying the source-driven parsed busy tree's law;
full quasi-reversibility and reversal transfer remain unproved.

`PoissonPatternScale.law_smul` proves that a finite scalar can be moved
between the mark measure and the rate without changing the full pattern
law. `PoissonGeneralKernel.chronological_first_kernel` extends the literal
minimum/remaining-pattern kernel to any atomless probability mark measure
on the unit service interval.

`PoissonRemainingKernel` now gives the full remaining-service cloud
kernel. At own-service position `a < 1`, the cloud has Poisson rate
`rate * (1-a)` and marks uniform on `(a,1]`. `first_kernel` gives jointly
the next own-service mark `x` and the full remaining cloud, with density
`rate * exp (-rate * (x-a))` over `x > a`, and remaining pattern law with
mark measure restricted to `(x,1]`. `first_event_kernel` includes the
no-further-interruption completion atom `exp (-rate * (1-a))`.
`completion_eq_external` proves exact equality of that atom with the
completion event under the actual external exponential gap clock.
The fully served boundary `a = 1` gives an empty remaining pattern.
These are checked finite-cloud laws; matching the entire arrival branch
to the external gap clock, composing child busy periods, and proving the
full source-driven parsed-tree law remain unfinished.

`LCFSArrivalClock.arrival_mark_law` now identifies the actual censored
external exponential gap, pushed forward to the parent's own-service
mark, with the remaining-interval measure weighted by the exponential
arrival density. The proof uses translation of the exponential density,
the measurable unit-interval embedding, and the exact inactive-clipping
property on genuine arrival gaps; endpoint conventions agree as measures.

`LCFSServiceKernel.measurable_resumeIntegral` proves the required joint
remaining-pattern integrals are measurable in the next mark.
`arrival_integral` transports arbitrary measurable joint tests of that
mark and all remaining pattern points through the external gap law.
`source_event_kernel` combines this with the exact completion atom, and
`source_cloud_agreement` proves equality with the full chronological
remaining-cloud first-event kernel. The source-side test integrates the
remaining-pattern law on the arrival branch. This is not yet a proof that
the entire future source-driven interruption pattern has that law: the
next step must compose the verified event kernels through actual child
busy-period restarts and identify the resulting parsed-tree distribution.
Full LCFS-PR quasi-reversibility and reversal transfer remain unfinished.

`LCFSChildEmbedding` now proves the concrete event-level child busy-period
composition for the residual queue and its full recorded history.
`next_lift` embeds a nonempty child prefix above arbitrary older residual
jobs, translates its epochs, and appends the preceding global history.
`iterate_lift` and `returned_source_lift` propagate this equality through
the child's actual first return, including the child's final completion.
`embedded_source_return_law` identifies the distribution of the actual
global queue at that child return with the lifted child stopped law.
`lifted_return_joint_law` proves that the complete translated/appended
history at return remains jointly independent of the untouched iid tail
and residual exponential gap. No independence of the child's recorded
duration or event history from itself is assumed; all stopping bias is
retained in that history law. Matching the tree-parser frames and their
attachment at child return, then the full parsed-tree law, is still needed.

`LCFSChildTreeEmbedding` now supplies that parser attachment.
`consume_embed` proves that parsing a translated child event inside its
parent is exactly local parsing followed by embedding: only the bottom
child frame's birth mark is rebased, while older frames are suspended.
On return the complete child tree is attached at that saved mark without
advancing the parent's own-service clock. `initial_lift` seeds this from
the actual parser state before the arrival, and `embedded_child_tree_return`
propagates it through the actual source-driven child's first return.
Global time advances by the child's full unit-work count.

`LCFSChildReturnLaw.resumed_source_joint_law` transfers this pathwise
attachment to the joint law of the resumed parser state and unused input.
`resumed_unit_source_joint_law` gives the same result directly on the fresh
unit-job source law, ready to compose with the arrival restart. The child's
tree has the actual `LCFSParsedTree.law`; its unused iid tail and residual
exponential gap retain their independent original laws. These results do
not yet identify the joint law of every interruption of the parent with
the Poisson/uniform construction. That recursive composition, and the
subsequent stationary reversal and quasi-reversibility transfer, remain
part of the active completion goal.

`LCFSParserProcess` now evolves residual work and partial-tree parser state
directly. Its evolution and stopping time agree with the recorded-history
source construction. `LCFSParserChildProcess.return_context_law` proves the
joint child-return law in this process, retaining the suspended residual
stack and requiring no witness event history for the parent context.

`LCFSParentReturn.actual_preemption_return_law` composes an actual parent
preemption with the complete concrete child busy period. The preempting
exponential gap is retained jointly; the resumed state contains the actual
child-tree law and a fresh independent input stream. The result integrates
over the full preemption subprobability measure, preserving its weight.
Repeated parent interruptions, the full busy-period law identification,
and stationary reversal and quasi-reversibility remain unfinished.

`LCFSParentKernel` now composes these returns for random parent states.
`finite_interruptions_law` retains every completed child tree, every branch
weight, and independent unused input after any finite number of genuine
parent interruptions. `LCFSParentStopped` proves that the accelerated
exploration skips only chronological queue events, terminates almost
surely, and has exactly the original stopped source law. Its finite
macro-branch sum is therefore the actual stopped pushforward.

`LCFSParentCompletion.parsedTree_branching_law` identifies the concrete
parsed-tree law with the complete expansion over all finite numbers of
parent interruptions followed by completion. Each child payload has the
actual source-driven child-tree law, with independent remaining input;
the exponential preemption and completion weights are retained. This is
a proved branching identity, not an assumed law identification. Turning
this chronological expansion into the marked Poisson/uniform law, or an
equivalent trace-reversal argument, remains necessary. The stationary
reversal transfer, full Poisson source contract, and concrete certified
quasi-reversible queue instance are still unfinished.

`LCFSOwnService` now expresses the root's concrete preemption/child-return
law in own-service coordinates. A preempting gap advances the root's own
service; the child then advances chronological time by its work count
while suspending the root. The attached payload has the actual parsed
child-tree law. Completion assembles the accumulated child trees.

`PoissonPayloadKernel` and `PoissonPayloadRemaining` extend the literal
earliest-time/remainder kernel to marks carrying arbitrary independent
payloads, including the completion atom and intervals after a partial
amount of own service. Payloads and their time marks remain paired in
the complete remaining pattern. `LCFSPayloadServiceKernel` proves the
corresponding exponential-source first-event identity, and
`LCFSOwnService.marked_source_cloud_agreement` specializes it to the
actual child-tree law. The source-side arrival test integrates the marked
remaining-pattern law; the theorem is a kernel identity, not yet an
identification of the entire actual parent pattern. Composing it with
the complete chronological branching expansion remains necessary before
the reversal and quasi-reversibility claims can be concluded.

`PoissonPatternRemoval` proves that selecting a used mark preserves the
whole pattern up to permutation, with time/payload pairs intact. It gives
the complete symmetric-pattern recursion, separated by the number of
direct children and expressed using the genuine exponential arrival
clock. `LCFSAssemblyPermutation` proves that arbitrary permutations of
the parser's child list preserve total work and the complete packet
records. Thus the count/arrival-departure-measure trace is a measurable
symmetric observable. `patternIntegral_zero` and `patternIntegral_succ`
give its full marked-Poisson recursion in the queue's own-service
coordinates, including previously accumulated children. Identifying the
actual queue's finite-branch integrals with this recursion is still
required before claiming the complete trace law or its reversal.

`LCFSBranchIntegral` now supplies that identification. Its measurable
branch functional equals the actual parent interruption/completion
integral for every finite number of children. In own-service coordinates
it equals the corresponding marked Poisson pattern integral. Summing all
child counts proves `trace_branching_integral` and `trace_branching_law`:
the actual source-driven busy-period trace satisfies the complete
Poisson-count/uniform-mark branching identity, with independent actual
child-tree payloads. The trace retains total work and the full packet
arrival/departure counting measure. The proof does not identify raw
labeled tree laws, whose child orders differ. Reversal of this concrete
trace law, its agreement with the recorded packet-lifetime construction,
and stationary reversal/Poisson-output certification remain unfinished.

`LCFSTraceTransform` and `LCFSTraceAssembly` now construct measurable
time shifts, reversal, and parent assembly using child traces alone.
They agree with the parser's tree construction on actual finite traces.
Reflecting distinct uniform time marks and reversing child traces
commutes with parent assembly. `LCFSTraceCovariance` proves that both the
concrete parsed trace law and its reversal solve the same branching
equation.

`LCFSTraceUniqueness.fixed_point_unique` proves uniqueness of probability
solutions by induction on the finite integer work-count cutoff: a parent
below cutoff N+1 has every child below cutoff N. Consequently,
`concrete_reversal` proves reversal invariance of the concrete parsed
busy-period trace law. This does not yet establish stationary queue
quasi-reversibility. Agreement of the assembled trace with the recorded
source packet lifetimes, stationary regenerative reversal transfer, the
full Poisson source/output contracts, and full-state independence and
certification still need to be completed.

`LCFSChronologicalRestart` now proves the joint source factorization after
every finite number of chronological events, including absorption after
the queue empties. In particular, all explored gaps are positive almost
surely. `LCFSChildPlacement` and `LCFSParserLayout` track suspended frames,
actual packet birth epochs, child offsets, and the complete measure of
completed packet lifetimes through arrivals and completions.

`LCFSParsedPacketAgreement.returned_packet_measure` proves that the
assembled parsed-tree packet measure equals the chronological lifetime
parser's measure. `concreteLaw_from_source` identifies the complete trace
law with the actual external-source busy-period law, jointly with its
work count. Consequently `source_busy_reversal` proves reversal of the
actual source-driven busy-period packet trace. Stationary regenerative
path-law transfer, the full Poisson source/departure contracts, and
full-state independence and certified queue construction remain open
parts of this formalization.

`LCFSConcreteMoment` proves that the actual source busy-period work count
is integrable and has mean `1 / (1 - rate)` for `0 < rate < 1`.
`LCFSConcreteCycles` constructs the equilibrium suspension of iid actual
busy-period traces and exponential idle intervals, proves its stationarity
and path reversal, and computes its cycle frequency as `rate * (1 - rate)`.
This suspension has not yet been identified with `LCFSSourcePaths.law`.

`LCFSBusyRegeneration.concrete_prefix_joint_law` proves that extracting any
finite number of successive actual busy periods and idle gaps gives the
iid concrete block law, jointly with an independent untouched source.
The remaining identification must relate concatenated blocks to the full
stationary source-driven packet path. Full Poisson source/departure laws,
full-state independence, and the concrete certified queue remain unfinished.
`LCFSInfiniteRegeneration.cycles_preserving` identifies the entire infinite
sequence of extracted concrete busy/idle blocks with an iid process.
It also proves independence of the complete future sequence from each
finite prefix. `LCFSSourceRegeneration` identifies the restarted source's
unused gaps, chronological packet indices, and exact root epochs. Its
`sourceBlocks_law` identifies the iid law of blocks read directly from the
original source. `sourceBlocks_future_packets` reconstructs the complete
future packet-lifetime measure by concatenation, retaining the paired
arrival and departure epochs. `future_packet_law` consequently identifies
the full future packet-path law at a busy root with iid block assembly.
The equilibrium stationary law identification is still unfinished, as
are the full Poisson contracts, full-state independence, and certification.
`StationaryRootSampling` proves that finite random changes of time origin
have a vanishing effect on expected bounded occupation averages, even
when the random shift has no finite mean. `rooted_average_tendsto` transfers
a bounded stationary observation's mean to the expected time averages of
its rooted future law, assuming an almost-sure path identification.
`IndependentCycleSampling.future_preserving` proves that normalized
length-biased phase sampling preserves innovations independent of the
sampled roof. `LCFSSourceRootSampling.nextRootCycles_preserving` applies
this to the actual stationary source: its complete future block sequence
viewed from the next arrival has the iid concrete block law.
The corresponding cycle-side root sampling and future-path restrictions
still need to be connected to complete the stationary law transfer.
`IIDArrayPair.zip_preserving` proves that independent iid arrays zip to
an iid array with the product mark law, by identifying all finite joint
marginals. `LCFSCycleRootSampling.stationary_futureBlocks_preserving`
then proves that all blocks after the next busy root have the unchanged
iid concrete law under equilibrium cycle sampling. `LCFSTraceSupport`
proves that actual packet lifetimes lie within their recorded busy duration.
`PacketFuture` supplies measurable future restrictions and views.
`LCFSCycleFuture.ae_root_future_match` proves the full almost-sure future
packet-path identity needed to apply the stationary time-average comparison
on the cycle side. Source-side future restriction and the final stationary
law equality still need to be connected; the full quasi-reversible queue
instance is not yet proved.
`LCFSSourceFuture.ae_root_future_match` now completes the source-side
future packet-path identification. `MeasureExhaustionLaw` proves that laws
of arbitrary measures are determined by restrictions to an increasing
measurable exhaustion, including a measurable reconstruction map.
`LCFSStationaryIdentification.future_law_eq` applies the bounded occupation
sampling theorem to the two concrete rooted future laws.
`stationary_law_eq` then proves equality of the full two-sided stationary
source-driven and equilibrium cycle packet-path laws. Consequently,
`source_path_reversal` proves full stationary packet-path reversal for the
original source-driven LCFS-PR queue, and `departure_reflected_source_law`
identifies its complete departure law with the reflected external-source
law. These results have no assumed stationary-law identification or input
Poisson-count premise. The full external `IsPoisson` independent-count law,
full residual-state independence, and concrete certified queue construction
still need to be finished before claiming quasi-reversibility.
`ExponentialSourceReversal.source_reflection_preserving` proves reflection
invariance of the actual equilibrium exponential source (also at rate zero).
Its `lcfs_departure_source_law` therefore proves exact equality of the full
stationary departure-process law and the original external-source law for
positive stable rates. The independent Poisson-count contract and full-state
quasi-reversibility certificate remain separate unfinished obligations.
`ExponentialStationaryGenerator.sample_preserving` generates the actual
stationary gap/phase law from one iid exponential array. Coordinates at
nonpositive indices contain the past gaps and origin age; positive indices
contain the origin residual and future gaps. `LCFSFutureInput` proves
pathwise that the full residual stack depends only on the first group,
while the complete future arrival measure depends only on the second.
`stationary_future_input` and `joint_future_input` therefore prove full
residual-state/future-arrival independence on the original stationary
sample space and its joint state/packet-path space. The independent
Poisson-count contract and past-departure/full-state independence still
need to be established for the final concrete certificate.
`ExponentialIndependentIncrements` proves independence of the complete past
and future source point measures at every deterministic time cut, directly
from the iid generator, and proves absence of arrivals at deterministic
times. Counts of arbitrary measurable sets separated by a cut are therefore
independent. `ExponentialVoidLaw.source_Ioc_void` proves the exact empty-bin
probability `exp (-rate * T)` for every half-open interval of length `T`.
These results are concrete source properties; the full independent joint
Poisson-count contract is still unfinished.
`OrderedSourceCounts.counts_independent` proves mutual independence of all
finite collections of ordered open-interval counts. `SourceOccupiedBins`
identifies the full occupied-bin subset with a product Bernoulli law,
proves the exact binomial occupied-count masses, and their Poisson limit.
`SourceBinGeometry.eventually_count_eq_occupied` proves that sufficiently
fine bins count the actual distinct source points exactly.
`SourceIntervalPoisson.count_law` and `measure_count_law` then prove the
actual stationary source count is Poisson with mean `rate * T` in every
bounded half-open interval of length `T`, by dominated convergence.
The final joint count contract on arbitrary disjoint finite-volume Borel
sets and full-state/past-departure independence remain unfinished.
`SourcePoissonIntervals.joint_count_law` proves the complete independent
Poisson count law on every finite ordered half-open interval grid.
`SourceIntensity.intensity_eq` identifies the expected source measure on
all Borel sets with rate times Lebesgue measure. Its consequences include
almost-sure finite counts in finite-volume sets, zero counts in null sets,
and a quantitative count tail bound. `PoissonFiniteSums` and
`IndependentGroups` supply reusable finite-sum and disjoint-group
independence results. `SourceIntervalUnions.joint_count_law` then proves
the joint Poisson count law for arbitrary disjoint finite unions of cells
from a common ordered grid, allowing gaps and unordered regions.
Extending this joint law to all disjoint finite-volume Borel sets, and
proving full residual-state/past-departure independence, are still required
for the concrete quasi-reversibility certificate.

`RealIntervalRing.exists_approx` approximates every finite-volume Borel
set on the whole real line in Lebesgue symmetric difference.
`FiniteRealGrid.ring_joint_count_law` removes the grid representation
from the interval-union joint-law theorem by constructing a common finite
endpoint refinement. `SourceCountApproximation` bounds count mismatch
probabilities by the symmetric-difference intensity and proves eventual
exact count equality for summable errors. `DisjointRegionApproximation`
constructs simultaneous disjoint interval-ring approximations whose
volumes converge and whose source counts eventually agree almost surely.
`EventuallyEqualLaws` and `PoissonVectorLimits` pass the complete joint
Poisson laws through this limit.

`SourcePoissonProcess.isPoisson` now proves the FULL Poisson point-process
contract for the actual equilibrium source, including arbitrary disjoint
finite-volume Borel regions and the rate-zero boundary. Together with the
actual stationary departure/source law equality,
`SourcePoissonProcess.lcfs_departures` proves Poisson departures for the
source-driven stationary LCFS-PR queue at positive stable rates. This
closes the previously unfinished all-Borel input/output count-law
obligation. Full residual-state independence from past departures and
the final concrete quasi-reversibility certificate remain unfinished.

`ConcreteLCFSNode.queue` packages the actual joint stationary packet-path
and residual-stack process as a `QuasiReversibleNode.Queue`, with the full
list of residual service requirements as state. Its input Poisson law,
joint stationarity, and full-state/future-input independence are connected;
`poisson_output` supplies the proved stationary output law at stable rates.
This is not yet a `CertifiedQueue`: full-state/past-output independence
remains to be proved.

`LCFSStackReversal` proves a measurable involution exchanging remaining
work with attained service on unit jobs. It proves reversal of primitive
work-conserving service, arrival and completion steps, then reversal of
finite evolutions. `serve_trace`, `arrive_trace` and `run_trace` connect
these primitive traces to the existing executable residual-stack queue
operators, including multiple completions during a service interval.
`LCFSTimedReversal.observe_reverse` proves reflection of all boundary-event
times with arrival/departure exchange, and `cut_reversal` preserves the
entire complemented stack at a reflected cut. Identifying these finite
reversed traces with the concrete two-sided stationary driven process is
still needed before transferring the full-state independence certificate.

`LCFSRegularTrace` strengthens finite traces with strict interior service
requirements for suspended jobs. The regularity conditions are preserved
by reversal and are verified for actual finite queue runs with positive
interarrival gaps. Its interpreter theorem identifies regular traces with
the existing arrival/service updates after normalizing completion zeros.
`LCFSArrivalReplay.state_unique_of_arrival_measure` proves that an
unlabeled timed arrival point measure and elapsed time determine the full
stack at an interior cut. `finite_reverse_state_measure` therefore
identifies the reverse-driven stack with the complemented original stack
as a conclusion, using the reflected departure point measure as input.
`FiniteCountingUniqueness` provides the finite counting-measure uniqueness
result used to recover sorted arrival epochs without packet-rank labels.
`LCFSStateInterior.joint_interior` proves the actual stationary full stack
has every residual strictly between zero and one almost surely, directly
from the iid equilibrium source generator. The localization and
identification of the finite reversed traces within the two-sided
stationary process, followed by the past-output independence transfer,
remain unfinished.

`RealRationalCounts` proves that rational interval counts determine a
finite real measure. `FinitePointDecoder` constructs a measurable sorted
point-list decoder using countable interval observations and a standard
Borel space of finite-list codes; it recovers every sorted finite counting
measure exactly. `FiniteListFold` proves measurability of variable-length
folds for the project's finite-list measurable space.
`LCFSFiniteReconstruction` uses these results to construct measurable
empty-start LCFS replays directly from point measures. Every bounded
reverse reconstruction of the actual stationary queue is proved
independent of its entire past departure process.
`LCFSReconstructionReset.window_state_after_reset` proves exact full-state
recovery whenever the observed finite window has a regular trace through
an empty queue time, even when its far-end state is nonempty. This follows
from workload monotonicity and the finite reversal theorem. It remains to
verify the needed finite-trace/departure-measure identifications for the
actual two-sided process and transfer the resulting eventual agreement;
full-state past-output independence and the final certificate are still
unfinished.

`LCFSChronologicalTrace.source_history_realizes` connects the actual
chronological explorer to regular primitive traces, preserving the full
stack, real clock and complete event history. `LCFSChronologicalDepartures`
identifies recorded completion events with packet-lifetime departure
marks; `busy_trace` proves exact source departure-measure agreement for a
completed busy block.
`LCFSContinuingExplorer` extends the same explorer through idle periods
and proves agreement with the stopped explorer through its first return.
`LCFSContinuingClock` retains exact source epochs and unused innovations,
proves the arrival/completion balance, and constructs finite regular
traces reaching every finite horizon. `LCFSContinuingPackets` proves that
arrival identities and the lifetime/work invariant continue to match the
original source through all successive busy periods. Completeness of the
departure records at arbitrary time cuts, localization to the stationary
state, and the final reconstruction agreement remain to be established.

`LCFSContinuingRecords` extends completion-event/record correspondence
across idle restarts and bounds all recorded epochs by the event clock.
`LCFSDepartureCompleteness.completed_iff_departure_le` proves that a
natural-indexed source packet is recorded as completed exactly when its
true departure time is at or before that clock. Pending packets have
strictly later departures, and unallocated packets have not yet arrived.
`FiniteCountingWindows` preserves multiplicities when converting finite
identity lists to restricted departure measures.
`LCFSRecordedDepartures.recorded_eq_nat_restrict` proves exact equality
with the time-restricted natural-index departure measure.
`LCFSEmptyRoot.recorded_eq_source` extends this equality to the full
original two-sided source at a genuine empty root: all earlier packets
have already departed. Its forward-stack representation also identifies
the two-sided state with replay from that empty root. Arbitrary-time
trace cuts and stationary reconstruction agreement remain unfinished.

Checkpoint 056: `LCFSObservationCut` constructs exact real-time cuts of the continuing explorer, processing all events tied at the cut. `LCFSObservationDepartures.source_cut_trace` identifies their finite departure point measures with the actual two-sided source at an empty root. `LCFSSourceReplay.cut_state` proves full residual-stack agreement with the causal source state, and `LCFSObservationRestart.cut_to_later_cut` continues the regular dynamics between observation cuts. These are proved deterministic identifications; the eventual stationary reverse-window reconstruction and full state/past-output independence remain unfinished.
Checkpoint 057: `LCFSWindowRecords.source_window` identifies full causal residual-stack dynamics and the exact source departure point measure jointly on a real observation window. `LCFSRealWindows.eventually_source_window` removes event-index conditions for sufficiently long windows from an empty root. `LCFSFutureEmpty` proves genuine empty pre-arrival points arbitrarily far in the future from backward stability and finite busy blocks. `LCFSDrainTrace` proves that fitting work is removed by finitely many actual chronological completions and connects the work bound to causal empty-input states. Full stationary reverse-window reconstruction and state/past-output independence remain unfinished.
Checkpoint 058: `LCFSEventResets` locates actual empty chronological histories after any specified time. `LCFSResetWindows` gives exact source observation traces split at such a reset. `LCFSShiftedWindows.eventually_reconstruct` proves exact reconstruction of the full residual stack from every sufficiently long future departure window. `LCFSRebase.eventually_reconstruct_at_bracket` removes the empty-origin assumption by selecting an actual finite-past empty root, preserving causal states and the full departure measure under relabeling and time translation. These deterministic results still need application to the stationary sampling law and the independence limit before the final quasi-reversibility certificate is complete.
Checkpoint 060: Work toward the butterfly bound using LCFS-PR has begun. `FirstLevelServiceConversion` extends the existing discipline-neutral departure comparison in `ServiceDisciplineConversion` to cut-population comparison for arbitrary feasible unit-work service traces. `LCFSArrivalMean.sojourn_mean` proves integrability and the exact mean `1/(1-rate)` for every actual arrival-indexed LCFS-PR packet under the independent exponential-gap law. `ButterflySourceCones` proves the disjointness and exact recursive decomposition of the first-level source sets of predecessor ports. The final stationary FIFO bound is not yet proved: concrete service-trace instantiation, stationary marked-packet/Palm accounting, the butterfly symmetry/independence identification, and the resulting level-delay recursion still need connection.
Checkpoint 061: `ButterflyDecomposition.decomposition` gives an explicit isomorphism of the actual directed, port-labelled consecutive-stage subgraph with a disjoint union of smaller butterflies. For `s + k ≤ d`, the block from vertex level `s` through `s+k` consists of exactly `2^(d-k)` copies of the `k`-dimensional butterfly. The bijections preserve vertices, arcs, source/target incidence, and straight/vertical ports; no arc changes its component. The component is the word of address bits outside the block, and the internal address is the word of bits changed within the block. `afterFirstDecomposition` and `after_first_has_two_components` specialize this to two `(d-1)`-dimensional butterflies after deleting the first stage. The convention is `k` stages and `k+1` vertex levels, including zero-stage boundary cases.
Checkpoint 062: `ButterflyBlockTransport` transports the actual FIFO routing/merge recursion through the block isomorphism and identifies it with the original network's suffix and arc departures. `ButterflyComponentLaws` preserves the iid source and complete routing laws under component restriction and proves independence of disjoint components' source tuples. `LCFSStationaryPackets` constructs the actual stationary marked arrival/lifetime records from the source-driven LCFS paths, proves their exact finite time intensity and arrival rate, and instantiates Campbell/Little accounting for those records. The final FIFO queue-size bound is still unfinished: the Palm mean and physical-population identifications, concrete LCFS comparison coupling, and expected-delay recurrence still need assembly.
Checkpoint 063: `RenewalPalmOverlap`, `RenewalPalmTransport`, and `RenewalPalmOccupation` prove the renewal-window mass-transport identity directly from the original equilibrium gap/phase law, including its time-sampling length bias and boundary conventions. `LCFSPalmLaw.palmDuration_eq` identifies the actual constructed stationary Palm duration law with the ordinary arrival-rooted LCFS lifetime law. `meanDelay_eq` gives the exact stationary arrival-average delay `1/(1-rate)`, and `occupation_mean` gives marked packet occupation mean `rate/(1-rate)`. No Palm-law identification or mean-delay bound is assumed. The physical residual-stack population identification and the concrete butterfly conversion/recurrence assembly remain unfinished.
Checkpoint 064: LCFSPopulationCut, LCFSPhysicalPopulation, and LCFSPopulationMean identify the actual residual-stack length with stationary marked-packet occupation, including arbitrary real observation times and event ties. The concrete certified LCFS-PR queue has exact finite stationary mean population rate/(1-rate), including service. The reusable MeanBound interface is instantiated at every stable nonnegative rate, with the genuine empty probability model at zero. The butterfly bound remains unfinished: concrete FIFO/LCFS coupling and the actual level-delay recurrence still need assembly.

Checkpoint 065: `FifoLCFSPopulation.population_le_lcfs` compares actual physical stationary FIFO and LCFS counts on identical unit-work input, using the common workload and unit residual bound. It also proves the concrete stationary single-FIFO mean bound under Poisson input. `LCFSCompletionComparison` turns this into chronological completion-count and FIFO departure-rank inequalities at arbitrary real cuts. `LCFSDepartureRanks` constructs the actual empty-start chronological LCFS output by its first event history with k+1 completed records, proves every rank exists on proper clearing inputs, and proves the output is ordered and no earlier than FIFO. Nonnegative shifts of the first arrival are covered. `ConcreteLCFSFirstLevel` propagates this physical comparison through the butterfly's actual local-arrival routing, merges, and downstream FIFO recursion, including genuinely empty output ports. This avoids assuming a feasible-service-trace certificate for LCFS. The final stationary butterfly mean bound is still unfinished: the original joint Poisson/routing law must be connected to the mixed stationary conversion and the actual expected-delay recurrence.

Checkpoint 066: `OrderedPointRecovery` proves that an ordered simple two-sided point measure uniquely determines its integer indexing once index zero is the last strictly negative event. It identifies the original exponential gaps and equilibrium phase, and extends rational-count uniqueness to locally finite infinite measures. `PoissonSourceDecoder` constructs a measurable decoder on a full-measure regular sample set and proves both almost-sure inverse identities and exact preservation of the original gap/phase sampling law. `LCFSOnPoissonSource.realize` therefore constructs the actual full stationary LCFS marked path and residual-stack process as a measurable function of the supplied Poisson input measure. It keeps that arrival measure itself, has the proved concrete joint law and mean, preserves the full Poisson point-measure output law, and preserves independence across independent queue inputs. These results cover positive stable rates; the existing empty queue certificate remains the zero-rate model. The final butterfly theorem still requires the routed input joint-law identification, stationary mixed-network coupling, and expected-delay recurrence.

Checkpoint 067: `PoissonCloudComplex` proves the complex generating functional of a finite Poisson cloud. `PoissonColourCounts.joint_law` proves the exact product law of independent Poisson colour counts for any finite categorical mark law; its Boolean specialization has rates given by the original p and 1-p routing probabilities, including zero and one. `RandomMarkedCount.counts_joint_law` extends this to a random measurable finite set of arrival identities, selected by the entire source path independently of the iid marks, whenever its cardinal has the Poisson law. This avoids any conditional uniform-location assumption for packets in a time window. The remaining splitting task is to instantiate the measurable finite selection with the actual two-sided arrival indices in disjoint windows and identify the joint routed point-measure law. The stationary butterfly recurrence and final bound remain unfinished.

Checkpoint 068: `FiniteArrivalSelection` constructs measurable finite sets of actual two-sided arrival identities, proves their exact point-count accounting, and proves their Poisson cardinal law in every bounded half-open window. `RoutedPoissonWindows.joint_window_law` identifies the actual two routed input counts, on the original marked stationary source sample, with the independent Poisson colour-count law. Routing is the existing local-arrival-index routing; the input measure is the time marginal of the existing routed FIFO packet construction. `DisjointMarkedBlocks.generating_functional` extends the random-selection calculation to multiple disjoint path-selected arrival blocks with independent Poisson cardinal counts. Applying this to disjoint source windows and identifying the resulting whole routed point-process law remain unfinished, as do the stationary mixed-network coupling, expected-delay recurrence, and final FIFO butterfly bound.

Checkpoint 069: `DisjointMarkedColours.joint_law` proves the joint product Poisson colour-count law across all disjoint random arrival blocks. `PoissonWindowFamily` proves that the actual finite arrival-index selections for disjoint bounded intervals are pathwise disjoint and have mutually independent Poisson cardinal counts under the original equilibrium source law. `RoutedPoissonFamilies.joint_law` combines these results and the original source/routing factorization: every finite vector of counts across both output ports and any disjoint bounded half-open intervals has the exact independent Poisson law. Its rates are lambda times p or 1-p times interval length, including p=0, p=1, and zero-length intervals. No load assumption is used for this input theorem. Whole point-measure law identification from these finite count vectors, the stationary mixed-network coupling, and the final butterfly expected-delay recurrence remain unfinished.

Checkpoint 070: `RoutedPoissonSourceLaw.joint_law` proves the full joint point-measure law of the two actual locally routed inputs: they are independent Poisson source measures at rates lambda*p and lambda*(1-p). This is proved on the original marked source sample, including p=0 and p=1 with genuine zero-rate empty measures. `PoissonPointLawRecovery` supplies measurable rational-count recovery and joint-law identification for Poisson families, including zero-rate coordinates. `GridCountRefinement` refines any finite family of overlapping rational intervals into a finite disjoint grid and uses projective uniqueness to identify the entire joint point-process law from disjoint bounded-interval counts. `RoutedPoissonMeasureCounts` proves the finite-count conversion to the point-measure representation; `PoissonSourceFamilyCounts` proves the matching reference joint count law for different and zero rates. No queue load bound is required for this input theorem, and no routed Poisson law is assumed. The LCFS output construction can now be applied to these actual inputs. The stationary mixed-network coupling, expected-delay recurrence, and final FIFO butterfly bound remain unfinished.

Checkpoint 071: `LCFSStableSource` extends the concrete input-driven LCFS marked path and residual stack to every nonnegative stable rate, using a genuine empty path and stack at zero. It preserves the supplied arrival measure and proves the exact physical population mean and Poisson output law. `LCFSRoutedSwitch` applies this construction to the actual two routed input measures on the original source-and-routing space, proves the full joint independent Poisson output law, and proves that its exact expected total population, including service, is lambda*p/(1-lambda*p)+lambda*(1-p)/(1-lambda*(1-p)). The full load condition lambda*max(p,1-p)<1 is used; lambda itself may exceed one, and p=0 or p=1 is included. `LCFSRoutedLayer` proves joint Poisson independence across every output queue of the first level and the same physical mean at every switch. Its source law specializes to the existing butterfly source law. This completes the concrete first-level auxiliary calculation; downstream Poisson merges, the stationary FIFO/mixed coupling, the expected-delay recurrence, and the final FIFO bound remain unfinished.

Checkpoint 072: GroupedPoissonCounts and PoissonMergeFamily prove full independent Poisson point-process laws for disjoint finite superpositions, including zero rates. ButterflyPoissonMerges applies this to the actual first-level LCFS outputs and butterfly wiring, giving jointly independent Poisson arrivals of rate lambda at all next-level switches. LCFSTailBoundary retains these actual arrival measures while attaching fresh iid local-arrival routing marks and recovering the original marked-source law. LCFSTailComponents restricts this construction to the two smaller butterfly components, proving their correct source laws, independence, and equality with the actual merged arrivals. These are concrete law identifications, not an assumed recurrence. The stationary FIFO/mixed coupling, actual expected-delay recurrence, and final FIFO bound remain unfinished.

Checkpoint 073: `LCFSEmptyWindow` proves exact finite-past coalescence of empty-window LCFS replay with the physical two-sided stationary residual stack. The cutoff works for every later arrival index and every later real observation time, including event boundaries. The proof compares actual workloads and clears both stacks at a genuine past empty point; it assumes neither stationary-limit convergence nor a coupling certificate. `LCFSTailFIFO` transports the complete original source-and-routing law to each actual downstream component and applies the existing physical FIFO construction there, jointly with equality of its incoming point measures to the actual merged LCFS outputs. This tail-construction application currently uses positive lambda and 0<p<1; checkpoint 072's boundary source laws already cover p=0 and p=1. The joint stationary FIFO/mixed comparison, actual expected-delay recurrence, and final FIFO bound remain unfinished.
Checkpoint 074: `LCFSEmptyDepartures` proves exact future point-measure coalescence of actual chronological empty-start LCFS departures with the two-sided stationary source. It identifies replay at any starting arrival index with the previously proved chronological explorer after restoring absolute time. At a genuine past empty point all omitted packets have departed; one past cutoff therefore works for all later departure windows and every finite explorer history. This complements checkpoint 073's uniform residual-stack agreement. The joint stationary FIFO/mixed comparison through downstream local-arrival routing, actual expected-delay recurrence, and final FIFO bound remain unfinished.
Checkpoint 075: `LCFSPoissonReplay` verifies the empty-window replay hypotheses almost surely for the decoder of the supplied positive stable Poisson source, using the original equilibrium sampling law. It proves eventual physical residual-stack agreement at all future real times and exact future departure-measure agreement for the concrete input-driven stationary LCFS queue. The outgoing measure is the actual constructed output, with its clock phase identified explicitly. No separate regular-input or stationary-limit premise is assumed. The downstream joint FIFO/mixed comparison, expected-delay recurrence, and final FIFO butterfly bound remain unfinished.
Checkpoint 076: `LCFSEmptyExtension` removes the empty-origin assumption from the actual finite-start FIFO/LCFS departure comparison. An artificial sparse past leaves every observed arrival and chronological LCFS event unchanged and supplies concrete queue instances for arbitrary regular finite windows. `OrderedNatPoints` proves that equal future point measures imply finite-prefix equivalence of ordered streams, including simultaneous events with multiplicities. `LCFSOrderedOutput` constructs measurable real chronological departure ranks, proves their monotonicity and divergence, and identifies their complete point measure with the physical empty-start LCFS replay. `LCFSReplayTails` combines this identification with past-empty resets: sufficiently early actual chronological replays have identical output tails after finite rank shifts. These streams now have the interface required by downstream FIFO merge and routing coupling. The stationary mixed-network comparison, expected-delay recurrence, and final FIFO bound remain unfinished.
Checkpoint 077: `LCFSPoissonTails` instantiates the physical ordered-replay comparison and tail equivalence on the supplied positive stable Poisson input. The FIFO/LCFS departure inequality holds almost surely on every finite truncation after the common clock shift, with no regularity or empty-origin premise left to supply. `PoissonFutureStream` constructs a measurable ordered future stream from the actual supplied Poisson measure, proves exact point-measure representation and divergence, and proves that any proper ordered stream agreeing with it after a finite time has an identical indexed tail after finite rank shifts. This supplies a Poisson reference stream for the downstream routing coupling. The stationary mixed-network comparison, expected-delay recurrence, and final FIFO bound remain unfinished.
Checkpoint 078: `LCFSStationaryTails` identifies the actual chronological empty-start output stream, with the original clock phase, and proves that replay from every finite arrival index eventually has exactly the actual stationary LCFS departure point measure. The proof uses a genuine future empty point, not an assumption of emptiness at the initial observation. Its almost-sure theorem couples each such replay, after finite rank shifts, to a measurable ordered representation of the actual stationary Poisson output. `NatMergePoints` proves that the actual chronological merge of two ordered proper streams adds their complete point measures, preserves multiplicities at ties, and remains proper. These results supply the physical stream interface for downstream mixed-network coupling. The complete downstream stationary comparison, expected-delay recurrence, and final FIFO butterfly bound remain unfinished.
Checkpoint 079: `LCFSMergedTails.butterfly_reference_merge` proves that merging the actual two finite-start LCFS port outputs couples, after finite rank shifts, to the actual next switch's stationary Poisson input. The result holds for every pair of finite starting arrival indices; its Poisson law is proved from the original source and local routing law. `PoissonFutureRate` proves the original forward rate for the decoded Poisson future and transfers mean gaps across equivalent tails. `LCFSBoundaryCoupling` instantiates the existing downstream FIFO coupling hypotheses on each actual smaller butterfly, proves preservation of the fresh iid routing law at the boundary alignment, and proves eventual physical workload agreement throughout every downstream FIFO queue. These component results currently use positive lambda and 0<p<1 under the original load condition. Identification of the complete recursively aligned stationary routing law, the stationary population/mean comparison, expected-delay recurrence, and final FIFO bound remain unfinished.
Checkpoint 080: `NestedRoutingLaw` proves preservation of the joint law of the entire source and all successively aligned routing layers. `AdaptiveNetworkRouting` instantiates the shifts with the actual FIFO coupling and identifies the right inputs as ordinary FIFO propagation on the transformed history. `NestedRoutingCoordinates` transfers this law to the original finite array representation. `FlatNetworkRouting` identifies that representation with the existing coupled network and proves its right-input law. `LCFSBoundaryRouting` applies these results to each actual LCFS-fed component: its actual Poisson future streams and complete recursively aligned routing array jointly have the original independent Poisson/iid-routing law. Queue-state observation laws, the stationary population comparison, expected-delay recurrence, and final FIFO bound remain unfinished.
Checkpoint 081: `AdaptiveQueueStateLaw` identifies the whole real-time workload path of the original aligned right-hand FIFO network with the ordinary FIFO path under the complete routing transformation. This retains joint dependence across queues, levels, and observation times. `LCFSBoundaryStateLaw.poisson_right_path_law` instantiates that identification on each actual LCFS-fed component and proves the exact ordinary FIFO path law with independent Poisson future inputs and independent original routing. Its `eventual_path_agreement` theorem gives simultaneous eventual workload equality with the actual finite LCFS-fed tail on the original probability space. Thus neither the right-hand queue-state law nor the physical downstream workload coupling is an assumed application premise. Stationary-limit/population accounting, the expected-delay recurrence, and the final FIFO bound remain unfinished.
Checkpoint 082: `FifoPopulationAccounting` proves exact physical unit-job FIFO population as the ceiling of remaining workload at every nonnegative time, including arrival and departure boundaries. `PacketCountAccounting` proves pathwise arrival/population/departure conservation without coupling packet identities across disciplines. `NatRoutingPoints` proves complete point-measure conservation under local-arrival-index routing, retaining multiplicities. `FifoLayerAccounting` proves conservation through the actual two-port butterfly wiring and identifies its dynamics with the existing ordinary FIFO model. `FifoPrefixAccounting` sums these identities through a network prefix and proves the finite first-boundary conversion inequality once the first queues' conservation balances and departure order are supplied. `LCFSFinitePopulation` proves those primitive queue conservation/comparison results for finite Poisson-source LCFS replay and proves eventual equality with actual stationary LCFS population. The whole-network first-queue instantiation, stationary mean comparison, expected-delay recurrence, and final bound remain unfinished.
Checkpoint 083: LCFSFirstPrefixConversion instantiates the physical finite first-level conversion comparison under the original Poisson source and local routing law, for every component prefix and observation time. PopulationPathLaw proves the complete count-observation path law and simultaneous eventual agreement from the physical workload coupling, with explicit measurability from the routing conjugacy. FifoPopulationPath identifies these observations with actual empty-start packet populations. BoundedCouplingExpectations transfers bounded observations through eventual coupling; FifoStationaryExpectations instantiates this on the constructed stable FIFO network. NativePoissonFuture identifies the native finite-start external streams with the same independent indexed Poisson futures used in the LCFS comparison. The full stationary mean comparison, geometric recurrence, physical delay identifications and final queue-size bound remain unfinished.

Checkpoint 084: NativeFifoHistory identifies the complete finite FIFO workload path of a concrete native stationary coupling with the ordinary independent Poisson future and original iid full routing array. It proves the native construction's actual output and queue-state identities, rather than assuming a finite protocol law. PoissonFifoLimits then proves bounded-observation mean convergence under that original input law to the constructed stationary state. LCFSTailExpectationLimits applies the physical eventual coupling and path law to prove the same bounded-observation stationary limit for the actual LCFS-fed FIFO tail. These are concrete limits with no stationarity, routing-law, or convergence hypotheses left for the application. Removing cutoffs, assembling the geometric recurrence, physical delay identification, boundaries and final bound remain unfinished.

Checkpoint 085: ClippedPopulation proves measurable bounded population observations and monotone removal of cutoffs, without assuming finite means. ClippedComparison transfers finite population inequalities to separate stationary means without uniform integrability or a common joint stationary limit. LCFSFiniteExpectation proves bounded stationary mean convergence of physical finite-start LCFS population. LCFSFirstExpectation instantiates every first port on the original source/full-routing space and bounds the resulting first-level mean contribution. NatSelectedPoints and RoutedPositivePoints identify complete routed positive-time point measures, retain multiplicities, and prove that the original shifted local-arrival routing selects exactly the indexed inputs used by the FIFO/LCFS comparison. These statements currently use positive rates and interior routing probabilities where positive streams are required. The final geometric mean recurrence, per-switch symmetry/prefix identification, physical delay identification and all-boundary final theorem remain unfinished.

Checkpoint 086: RealFifoBlockTransport applies the proved labelled graph isomorphism directly to the real-time FIFO arrivals and physical queue populations. OrdinaryLeftPath proves that constructing the aligned right comparison never changes the left physical path. LCFSPhysicalTailLimits proves bounded stationary expectation limits for the actual packet populations of the converted FIFO tail. FifoPopulationMeasurability establishes measurability of the physical finite queue, layer and prefix populations. FirstLevelSourceLaw proves the complete joint first-source/suffix-routing law, preserves the ordinary full Poisson/routing input law after the first origin shift, proves component restrictions retain their prescribed law, and identifies every actual first FIFO port input with the indexed input used in the comparison. Global prefix assembly, per-switch mean recurrence/symmetry, physical delay identification and boundary final assembly remain unfinished.

Checkpoint 087: ButterflyPopulationSums and FirstLevelPopulationDecomposition prove exact physical prefix sums and their decomposition into first queues and smaller butterfly components. GlobalFirstConversion instantiates the FIFO-to-LCFS conversion for the entire physical FIFO prefix under the original joint source/full-routing law. OriginalFifoPopulationLimits proves that the actual packet population on that same space has the constructed stationary bounded-expectation limit. ConvertedPopulationObservations proves integrability and the exact bounded expectation limit of the first-port-plus-tail comparison observations. The geometric stationary mean recurrence is now being assembled from these concrete identities; the per-switch final bound and physical delay identifications remain unfinished.

Checkpoint 088: GlobalPopulationObservations proves the concrete stationary clipped-prefix comparison from the global physical finite-prefix order and the instantiated first-port and tail expectation limits. StationaryPrefixRecurrence removes all cutoffs by monotone convergence, giving the unbounded stationary prefix mean inequality against the auxiliary first-level mean plus the smaller FIFO component prefix means. No comparison, law-identification, convergence, finite-mean or recurrence hypotheses are assumed. Its nodeBound_eq_paper theorem identifies the auxiliary expression with the paper's formula under the original load condition. The remaining work is stationary prefix dimension reduction and switch symmetry/cancellation, physical delay identifications, and final boundary assembly; this is not yet the final per-switch theorem.

Checkpoint 089: OrdinaryBlockPathLaw proves full original input/routing and physical path laws under restriction to an initial butterfly block. StationaryBlockMeans transfers that exact path identity through the concrete coupling limits and proves stationary prefix dimension reduction, without assumed component stationary laws. StationaryLevelMeans derives the recurrence within a fixed ambient dimension, proves finite prefix means, and cancels the prefix contribution to bound the stationary total population at each service level by its number of switches times the paper's auxiliary bound. Address symmetry is still being connected to obtain each individual switch's bound. Physical delay identifications and the final boundary assembly remain unfinished.

Checkpoint 090: ButterflyAddressTranslation proves that every address XOR translation commutes with the butterfly wiring and preserves the complete original source/routing and physical FIFO path laws. StationarySwitchMeans transfers this symmetry to the constructed stationary switch populations, proves every switch at a level has the same mean, and cancels the finite number of switches in the proved level-total bound. Its queue_size_bound_interior theorem proves the paper's per-switch stationary total FIFO population bound, including service, in every positive dimension for positive lambda and 0<p<1 under lambda*max(p,1-p)<1. It assumes no missing comparison, law-identification, mean, or recurrence hypotheses. The zero-rate/deterministic-routing boundary cases and physical delay/Palm identifications remain unfinished, so the overall end-to-end goal is still active.

Checkpoint 091: PoissonFifoPopulationComparison proves the physical scalar finite FIFO/LCFS population comparison. BoundaryPoissonInput identifies the actual deterministic-routing source future with the supplied positive Poisson future. BoundaryBoundedExpectations transfers bounded observations through the existing strong boundary coupling. BoundaryFirstMean derives the stationary first FIFO count bound from the scalar comparison and the concrete LCFS mean. BoundaryWorkloadDominance proves that every downstream deterministic-path queue is bounded by its first queue at a shifted time. BoundarySwitchMean then proves the full per-switch stationary bound at p=0 and p=1, including both output queues with the inactive one genuinely empty. These proofs leave no law, comparison, limit or mean hypotheses. The uniform all-cases theorem and physical delay/Palm identifications are the remaining assembly steps.

Checkpoint 092: CanonicalFifoButterfly packages the actual interior, deterministic-routing and zero-rate stationary constructions and proves one concrete all-cases queue_size_bound theorem with exactly the original load condition. Its System contains probability, actual workload snapshots, nonnegativity and stationarity; no desired population bound or missing queueing hypothesis is a field. The formula is now fully proved in every positive service dimension, including lambda=0, p=0 and p=1. Additional physical Palm/delay identifications remain ongoing and the broader goal remains active.

### Physical journey accounting checkpoints 111–113

The complete bound remains proved. NativeJourneyMarginals identifies the external-birth journey marginal with the actual output measure; LocalPacketFlow and NativeLocalMarginals identify the same packets' downstream local arrival/sojourn measures. PacketDurationReward proves the actual unit-arrival-window duration moment equals rate times Palm mean and stationary mean population. These identities are checked without extra law-identification assumptions. The cumulative mean identification and explicit physical expected-delay recurrence remain in progress; no completion claim is made for those additional results.

### Physical population partition checkpoint 114

JourneyPopulation.rootPopulation_eq_prefix proves almost surely, at every fixed real observation time, that the actual original external packets still travelling through a prefix count exactly its local queue populations. Its induction uses the actual journey release theorem and the complete local packet marginal identity; no independent tagged-packet law is postulated. PacketRewardTransport also proves a reusable stationary history-dependent packet-reward rebase identity. The cumulative Palm mean and explicit expected-delay recurrence are still being assembled.

## Completed physical Palm delay recurrence (checkpoint 115)

`JourneyPalmMean.durationLaw` is the normalized arrival-rate mixture of the actual external-packet journey Palm laws. `durationLaw_probability` proves it is a probability. Its marks are the actual elapsed times from external birth to departure after `n+1` service stages, not a numerical proxy derived from populations.

`weighted_mean_eq_stationary_prefix` and `physical_little_law` prove that total external arrival rate (number of first-level switches times lambda) multiplied by the physical cumulative Palm mean equals the actual stationary prefix population mean. These identify the partial-prefix construction with the full native network using the proved marked marginal laws. `meanDelay_ne_top` proves finiteness in every positive dimension.

`lcfsMeanDelay` is the arrival-rate mixture of the source-driven unit-work LCFS-PR lifetimes. `lcfsMeanDelay_eq` identifies it with the auxiliary per-switch population bound divided by lambda. `expected_delay_recurrence_lcfs` proves that extending the actual FIFO journey by one stage increases its cumulative mean by at most this LCFS mean; `expected_delay_difference` proves the ordinary real-valued subtraction form. `first_meanDelay_le_lcfs` supplies the first-stage case. The graph decomposition enters through `StationaryLevelMeans.same_dimension_recurrence`, whose concrete coupling and block-isomorphism proof is already instantiated.

The positive-rate interior Palm calculation is used where division by arrival rate is appropriate. The final queue-size theorem independently covers lambda=0 by the genuine empty source construction and p=0 or p=1 by the constructed deterministic-path boundary FIFO network. No positivity condition excluding those cases was added to the final theorem. The auxiliary discipline in this completed proof is LCFS-PR; this does not assert the separate PS quasi-reversibility theorem.

## PS replacement work: dynamics and deterministic reversal (116–117)

The completed LCFS-PR butterfly proof is unchanged. PSServiceDynamics now constructs the egalitarian residual-service evaluator and proves measurability, residual order preservation, unit bounds and exact work conservation. PSRegularTrace proves deterministic full-state and timed-event reversal; PSPhysicalTrace connects those traces to the actual evaluator. PSArrivalDynamics proves causal finite runs, their workload recurrence and reversible trace representations, and independence from the entire unused iid input tail. These are deterministic/finite-causality results. Stationary PS path-law invariance, concrete PS quasi-reversibility, Poisson PS output, and replacement of the LCFS auxiliary network remain unfinished. Candidate residual equilibrium and local current balance alone are not being used as substitutes for the missing path-law proof.

## PS local path geometry and normalization (118–119)

PSServiceSemigroup proves actual PS service composes over adjacent no-arrival intervals. PSNormalization proves each primitive PS trace step agrees with the evaluator after removing completed zero residuals, and proves finite trace uniqueness. PSFlightGeometry proves the full completion-clock/residual change of variables with its exact population factor. PSCellReversal proves measure preservation of valid no-event PS flights for arbitrary time-weight measures. PSCompletionKernel restricts the completion chart to the actual unique-first-completion cell and retains the exponential Poisson-avoidance weight jointly with all remaining residual coordinates. These are checked local dynamics/measure identities; assembly into the stationary full path-law reversal is still outstanding. The LCFS-PR final queue-size theorem remains the completed main result while PS replacement is in progress.

## PS reconstruction and virtual-time density reversal (120–121)

PSArrivalReplay proves exact finite-state reconstruction from only arrival epochs and the observation endpoint. PSFiniteReconstruction makes this a measurable point-measure reconstruction and recovers the full initial state of a completed physical PS suffix from its future departure window. PSVirtualCounts proves that virtual-time reversal preserves the entire multiset of arrival population factors (via matching all tail histograms), hence their product. PSVirtualPattern proves Lebesgue measure preservation, admissible-region preservation, and reversal invariance of the resulting weighted finite virtual-pattern reference measure, including its Poisson Janossy scalar. Identification of this reference measure with the actual stopped Poisson-driven PS busy-period law is still required. Consequently PS stationary quasi-reversibility and its network substitution are not yet complete. The LCFS-PR main theorem remains proved and unchanged.

## Exact finite physical/virtual clock map (122)

PSVirtualClock gives the explicit physical epoch formula from virtual unit-job birth times, proves continuity and strict monotonicity of each next-epoch map, constructs its inverse by the intermediate value theorem, and proves the complete finite busy-period domain bijection in every dimension (including the empty nonroot vector). The Jacobian and stopped-source law identification are the next probability-law obligations; no stationary PS certification is asserted yet.

PS progress (125): `PSClockCells` and `PSClockJacobian` prove the complete
physical/virtual busy-period change of variables, with density equal to the
product of the active-job counts. The map is a proved bijection on the busy
regions, and the finite affine-cell argument includes boundary ties.
`PSVirtualLifetimes` proves physical arrival/departure reflection of the finite
virtual pattern. `PSVirtualService.serve_spent` identifies virtual service
with the concrete PS evaluator, including simultaneous completions.
These results do not yet prove the source-driven PS busy-period law or its
stationary path-law reversal. The final butterfly theorem still uses LCFS-PR;
PS quasi-reversibility and substitution remain unfinished.

PS progress (126): `PSVirtualPatternPaths.reference_records_reversal` proves
the finite virtual reference law's reversal after observation as physical
packet lifetimes. The source-law identification remains to be proved; this
is not yet a quasi-reversibility theorem for the Poisson-driven PS queue.

PS progress (131): `PSPoissonPrefix` derives the independent exponential
prefix density from the actual infinite source and proves the completed
prefix measure identity. `PSArrivalCoordinates` proves the unit-Jacobian
gap-to-epoch map and identifies the physical busy-period domain.
`PSPoissonBusyInput.source_busy_arrival_law` proves the exact stopped input
law from that infinite source. `virtual_input_identification` and
`source_unique_virtual` identify its virtual input measure and unique
admissible virtual pattern. `PSVirtualFrameCoordinates` matches the frame
used by the reversal theorem to this source measure, including its domain,
Jacobian population weight, and Poisson factor; the principal theorem is
`reference_source_identification`. `PSVirtualEvolution` proves the causal
service and arrival updates, and `PSVirtualSchedule.driven_epochs` proves
agreement with the full finite chronological PS evaluator.
The complete marked PS path construction, its joint stationary source-law
identification, and stationary reversal transfer are not yet assembled.
PS quasi-reversibility is therefore still unfinished; the final butterfly
bound continues to use the proved LCFS-PR instance.

PS progress (132): `PSVirtualInputTimes` proves that the complete finite
clipped PS clock's arrivals equal the causal physical input coordinates,
that its root arrives at zero and its busy completion time is the total
number of unit jobs, and that its observed arrivals carry the actual
stopped Poisson source law (`observed_source_arrival_law`).
The stationary joint path-law construction and reversal transfer remain
unassembled; this is not yet PS quasi-reversibility.


PS progress (133): `PSBusyTermination` proves almost-sure finite busy
clearing for the actual stable Poisson source, disjointness of all finite
busy stopping events, and their measure partition of that source.
`virtual_busy_mass_one` derives total probability one for all virtual
busy-input patterns from this source partition, including the single-job
case. The proof reuses the existing discipline-independent unit-work
clearing theorem. Joint stationary PS path construction, reversal transfer,
and the final PS quasi-reversibility instance remain unfinished.

PS progress (141): `PSBusyTrace` constructs the probability law of full
finite PS packet-lifetime measures, including one-job periods, and proves
its reversal. `PSBusyCount`/`PSBusyMoment` identify the workload busy count
and prove its finite mean. `PSCycles` constructs the two-sided, length-biased
cycle path law, proves it is a probability law, and proves both stationarity
and full path reversal. `PSBusyInputSkeleton` identifies busy inputs jointly
with duration; `CycleLawTransport` and `PSCycleInput` then identify the full
stationary arrival marginal with the original Poisson source and prove
Poisson departures. Only source-input geometry is reused from the LCFS
cycle construction, not LCFS output properties.
`PSServiceRegularity`, `PSPastReset`, `PSStationaryState`, and `PSFutureInput`
construct the causal full PS residual state on the original source, prove
its real-time stationarity and independence from future arrivals.
`PSVirtualInverse` provides the measurable physical/virtual inverse and
identifies its stopped source law. `PSVirtualDepartureTrace` proves exact
completion epochs of physical PS service intervals. `PSJointQueue.queue`
assembles a stationary queue interface with that full causal PS state,
Poisson input/output, and future-input independence.
The remaining quasi-reversibility certificate is full-state independence
from past departures. Its future-departure reconstruction still needs the
complete marked-path/state agreement; a `CertifiedQueue` PS instance has
not yet been supplied. The final butterfly theorem still uses LCFS-PR.
PS progress (152): `PSVirtualSegment`, `PSVirtualTraceClock`, and
`PSVirtualScheduleTrace.complete_trace` construct complete physical PS
busy traces from virtual patterns, preserving elapsed time and both event
measures. `PSBusyTraceValidity` transfers this to the actual busy-record
format, including single-job periods. `PSRawBusy` and `PSRawCycles` retain
the sampled patterns, preserve the established stationary cycle law, and
prove almost-sure physical trace validity for every two-sided busy cycle.
`PSReplayCoupling` and `PSReplayInput` prove work-based coalescence at an
empty point and exact arrival-only replay. `PSFlowSplit`, `PSFlowInterior`,
`PSTraceSplit`, `PSCutReconstruction`, and `PSTraceLocation` prove splitting
at arbitrary real times with both event lists preserved, strict residual
interiority off a finite set of boundaries, and almost-everywhere
past-arrival/reversed-future-departure reconstruction within each completed
physical busy trace. `PSReverseInput` identifies the exact departure source
law and proves each bounded future-departure reconstruction independent of
the entire past departure process. The remaining obligation is eventual
reconstruction of the causal stationary full state across the two-sided
cycle windows; consequently PS `CertifiedQueue` and substitution in the
butterfly theorem are still unfinished.
PS progress (154): `PSWordComposition` proves exact physical concatenation
of completed busy traces and idle gaps, with elapsed time and both translated
point-process marginals preserved. `sample_concatenation` applies this to
all finite lists of cycles in the raw stationary sample, almost surely.
Identification of sufficiently large contiguous finite windows with the
global stationary path and eventual causal-state reconstruction remain open.
PS progress (164): `PSPacketSupport` bounds all recorded packet lifetimes
inside their busy span. `PSCycleGeometry` proves two-sided clock divergence;
`PSCycleWindow`, `CycleMeasureWindow`, `PSCycleProjection`, and
`PSCyclePhaseWindow` identify finite physical trace windows with the global
stationary arrival/departure measures at arbitrary observation phases.
`PSClearingReconstruction` proves exact backward reconstruction even when
the future window ends busy, provided it crosses a clearing; its forward
analogue erases an earlier initial state. `PSRunCoupling` proves exact
arrival-index coupling to the causal stationary PS stack. `PSIndexedReplay`
and `PSSourceWindow` connect real point-measure windows to chronological
replay. `PSSourcePastReplay.path_reconstruction` proves that every sufficiently
long integer past-arrival reconstruction equals the full causal stationary
state, almost surely on the stationary PS path law. The remaining
quasi-reversibility obligation is eventual agreement of the corresponding
future-departure reconstruction with that state. A PS `CertifiedQueue`
instance is not yet supplied; the completed butterfly bound still uses LCFS-PR.