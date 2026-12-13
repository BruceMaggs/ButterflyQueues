# Slotted-time FIFO butterfly

Import `ButterflyQueues.Applications.SlottedButterfly` for the complete
application, or `ButterflyQueues.Queueing.Slotted` for rounding, batch-law,
marked-population, and prefix-subtraction support.
All names below have prefix `ButterflyQueues.`.

## Public theorem

For independent asynchronous Poisson external sources of rate `lambda`,
independent local-arrival Bernoulli routing with parameter `p`, unit service,
and a positive integer number `m` of slots per unit, put `tau = 1/m` and

```
gamma = lambda*p/(1-lambda*p) + lambda*(1-p)/(1-lambda*(1-p)).
```

Under `lambda * max(p,1-p) < 1`,
`SlottedFifoButterfly.queue_size_bound` proves expected population at each
switch at most `gamma + 3*lambda*tau/2`.
`downstream_queue_size_bound` gives `gamma + lambda*tau` after the first level.
`real_queue_size_bound` gives the real expectation; `integrable_population`
proves integrability. All include `lambda=0`, `p=0`, and `p=1`.
Positive dimensions are written `k+1`, with `k+1` service levels and `k+2`
vertex levels, as in the continuous-time application.

The canonical process is invariant jointly under whole-slot shifts. The
bounds hold at every fixed observation phase `0 <= phase < tau`.
`phase_average_queue_size_bound` also gives the bound after averaging over an
independent uniform clock phase. No claim of real-time stationarity with an
unrandomized fixed clock is made.

The input population includes packets waiting to synchronize and packets in
service. The two output queues are summed at each switch. Service lasts one
full unit, or `m` slots; it does not shrink to one slot.

## Source and routing identification

`SlottedFifoButterfly.input_and_routing_law` proves the complete product law
of independent Poisson external point processes and the entire iid routing
array. `driving_sources_eq_records` identifies its source component with the
actual arrival measures recorded by the two first-level queues.
`certified_queue_size_bound` packages this law and the queue-size bound for
that same construction. There are no assumed Campbell identities, stationary
prefix comparisons, or routing-law hypotheses in the application theorem.

The proof retains original timestamps as latent tie-order information.
Rounding is monotone, and simultaneous arrivals keep their multiplicities and
original relative order. Fresh local routing is independent of the full
upstream history, including this tie order. Routing is indexed by local
arrival rank; packet identities need not match another tie convention.
The results concern queue populations and ranked cut events, not delay
comparison for a fixed packet identity.

## Construction and proof map

| Step | Implementation |
| --- | --- |
| Clock rounding, finite FIFO grid alignment, and one-slot cut sandwich | [SlottedTime](../ButterflyQueues/SlottedTime.lean) |
| Actual Poisson batch laws, mutual independence, and first moments | [SlottedPoissonBatches](../ButterflyQueues/SlottedPoissonBatches.lean) |
| Original source/mark history retained on the stationary sample; full nested product law after observation and origin changes | [SlottedRoutingLaw](../ButterflyQueues/SlottedRoutingLaw.lean) |
| Root record provenance, unchanged asynchronous birth measures, and full input/routing law on the actual record space | [SlottedSourceProvenance](../ButterflyQueues/SlottedSourceProvenance.lean) |
| Rounded streams remain regular; actual merge counts and unit FIFO service; joint slot stationarity | [SlottedStationarity](../ButterflyQueues/SlottedStationarity.lean) |
| Rounded records equal actual selected packet lifetimes; first and downstream physical FIFO recurrences | [SlottedPhysicalService](../ButterflyQueues/SlottedPhysicalService.lean) |
| Presence indicators and their stationary Campbell means | [SlottedMarkedPopulation](../ButterflyQueues/SlottedMarkedPopulation.lean) |
| Concrete rounded packet measures and their population accounting | [SlottedStationaryRecords](../ButterflyQueues/SlottedStationaryRecords.lean) |
| Interior population bound using the existing continuous-time FIFO theorem | [SlottedButterflyBound](../ButterflyQueues/SlottedButterflyBound.lean) |
| Genuine deterministic-path construction and empty inactive ports at p=0 or p=1 | [SlottedBoundaryRecords](../ButterflyQueues/SlottedBoundaryRecords.lean) |
| Boundary joint source/routing laws, including the empty rate-zero source with original routing noise | [SlottedBoundaryLaw](../ButterflyQueues/SlottedBoundaryLaw.lean) |
| All-parameter canonical process, joint stationarity, integrability, and public bounds | [SlottedFifoButterfly](../ButterflyQueues/SlottedFifoButterfly.lean) |

The coupling follows the slot-rounding principle in Stamoulis's thesis
Section 5.4. The implementation transfers the physical rounded lifetimes and
uses the already proved Campbell formula to compute their population means.
This avoids leaving stationary-limit identification as an application premise.
The original adjacent-prefix subtraction argument is also available separately
as `SlottedMeanBounds.paper_queue_bound`; its explicit premises are supplied
neither as axioms nor as fields of the canonical application.

## Build and checks

`lake build` checks both the existing library root and the focused slotted
application as default targets. They remain separate imports to keep the
combined Windows memory footprint manageable. Import the focused application
explicitly when using the new theorems.

`examples/Slotted.lean` covers slot-boundary conventions, negative times,
the interior application, zero traffic, and both routing endpoints.
`verification/SlottedAudit.lean` checks the axiom closure of the main support
and final application results against `propext`, `Classical.choice`, and
`Quot.sound` only. `verification/SlottedNetworkDependencyAudit.lean` checks that
the certified application uses the concrete joint-law and population proofs.
No new axioms, `sorry`, or `admit` are used.
