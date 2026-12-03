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

The complete two-sided stationary butterfly construction is also unfinished.
For positive source rate and 0 < p < 1, regular first-level departure
representations and a pathwise finite-depth construction with proved backward
drift are now checked. The joint real-time stationary network law, deterministic
routing boundary cases, and the final expected queue-size bound remain unfinished.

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
2. Assemble the full joint real-time law on the concrete indexed network,
   including selected-departure relabeling and measurable full-measure path
   spaces. Merge-coordinate measurability and real-time covariance are proved.
3. Complete identification with the existing selected-event FIFO and finite
   initially empty network definitions. The new indexed first-level departures
   represent the existing stationary marked departure measures exactly.
4. Prove Walrand-style network stability: convergence to the same stationary
   law from every admissible initial distribution. Negative backward drift and
   regular finite-depth remote-past constructions are now proved for positive
   source rate and 0 < p < 1. These do not alone establish full network
   convergence or finite stationary mean queue size.
5. Handle zero source rate and deterministic routing p = 0 or p = 1 throughout
   the network. Empty port streams require an optional/empty-stream interface.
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
full joint real-time stationarity and convergence claims remain separate.
