# ButterflyQueues

Lean 4 formalization of a queue-size bound for FIFO butterfly networks, using
processor-sharing comparison, stationary queueing theory, and Little's law.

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