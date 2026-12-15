# Stationary slotted FIFO hypercube bounds

Import `ButterflyQueues.Applications.SlottedHypercube` for the complete
concrete application. Its stationary process and joint input/routing law
are constructed; they are not hypotheses of the final bounds.

With `ρ = λp`, slot width `τ = 1 / slots`, and `ρ < 1`, the proved bounds are

* each outgoing directed edge: `ρ / (1 - ρ) + 3ρτ/2`;
* each node: `d * (ρ / (1 - ρ) + 3ρτ/2)`.

Local straight transfers take zero time; physical diagonal transmissions take
one unit and start on the slot grid. There is no straight-port load condition.
Opposite directions of a hypercube edge have separate queues. Population
includes packets in service and waiting for synchronization. Dimension zero,
zero traffic and both deterministic routing endpoints are included.

## Public application API

All declarations below are in `ButterflyQueues.SlottedHypercubeFifo`.

| Declaration | Result |
| --- | --- |
| `canonical` | Concrete two-sided joint queue-record process, invariant under whole-slot translations. |
| `per_edge_bound` | Bound for any outgoing directed-edge queue at every phase in `[0, τ)`. |
| `per_node_bound` | Sum over the `d` outgoing queues; no queue-independence assumption. |
| `real_per_edge_bound`, `real_per_node_bound` | Real expectations and integrability. |
| `phase_average_per_edge_bound`, `phase_average_per_node_bound` | The same bounds after uniform averaging over one slot. |
| `input_and_routing_law` | Independent rate-`λ` external Poisson sources jointly with all iid local routing arrays. |
| `driving_sources_eq_records` | The external sources are the actual first-level record births. |
| `certified_per_edge_bound` | Joint driving-law certificate and the queue-size bound on the same sample space. |

The load assumption is only `λp < 1`; examples include `λ > 1` with
`λp < 1`. Endpoint branches select their records and driving law together,
avoiding mismatched probability spaces after dependent case selection.

## Reusable coupling results

Import `ButterflyQueues.Queueing.SlottedBypass`.

`SlottedBypassRounding.upper` is grid ceiling, fixing boundaries. Strict
`Clock.next` would incorrectly add another slot at an already aligned input.
`physicalSwitch` synchronizes only diagonal ports; `physical_straight`
proves a straight departure equals its arrival.

`round_network` proves ceiling commutes with the mixed-service finite FIFO
network. `physical_batch_coupling` identifies the ceilings of asynchronous
arrival streams with the batch network at every level. `diagonal_departures`
identifies physical departures with ceilings of continuous mixed-network
departures. These results use local arrival ranks, allow ties and empty
streams, and assume no probability law.

`presence_split` separates eligible packets from packets waiting for a slot.
`waiting_for_slot_iff` identifies the latter with arrivals since the last
boundary, including after chains of instantaneous transfers.

`SlottedBypassPopulation.mean_population_le` proves a stronger conditional
transfer: for stationary lifetime records and an asynchronous birth assignment
with the same ceiling as the original births, expected population is at most
the original mean plus arrival intensity times `τ`. It uses Campbell's formula
for a whole-slot arrival envelope, without Poisson internal arrivals or
independence of delays.

`SlottedHypercubeBounds.per_edge_of_stationary_coupling` gives the displayed
edge estimate when supplied with the stationary coupling, intensity `λp`, and
continuous mean bound. `per_node_of_edge_bounds` sums the `d` outgoing directed
edges without independence. The real node version proves integrability too.
An alternative `per_edge_of_decomposition` leaves both population mean
estimates explicit as hypotheses.

## Two-sided stationary connection

`BilateralStreamAlignment` proves that chronological bilateral streams with
equal counting measures differ only by an integer label shift, including
multiplicities. `SlottedBilateralAlignment` makes that shift measurable,
aligns actual asynchronous streams with their continuous slot ranks, and
proves the corresponding joint routing-law preservation.

`SlottedBypassLayer` extends the original `BypassNativeFifoHistory` sample
space. Each actual merged stream contains exactly both incoming streams.
The transmitting output satisfies the slotted FIFO recurrence on its own
selected arrivals. Straight outputs are instantaneous selections. The
extension preserves agreement of ceilings and grid-shift covariance.

`BypassPacketHistory` retains the continuous physical packet lifetimes,
including zero-duration local transfers. `BypassPacketRates` proves the
arrival intensity `λp` by fresh-routing thinning and stationary flow balance.
It does not assert Poisson arrivals to downstream FIFO queues.

`SlottedBypassPacketHistory.selected_lifetimes` identifies actual slotted
records with their selected queue lifetimes. The retained `QueueRealization`
certificate proves release, FIFO recursion and grid-aligned completions at
every transmitting queue. Campbell's formula applied to a whole-slot arrival
envelope gives the stronger interior estimate `ρ/(1-ρ) + ρτ`, exposed as
`SlottedHypercubeInterior.per_edge_bound`. The public bound uses the common
`3ρτ/2` correction, including the deterministic-routing boundary model.

`SlottedHypercubeInputLaw` retains the original Poisson boundary and all fresh
routing arrays, proves their complete nested product law, and identifies its
observed sources with the actual root record births. No independent
replacement sources or routing sequences are introduced.

Rounding asynchronously only at virtual level zero is insufficient: a packet
can reach its first transmitting edge after several instantaneous transfers.
Both the finite and the two-sided constructions handle this synchronization
at the transmitting queue, wherever that first transmission occurs.

## Checks

```text
lake build
lake env lean -j 1 examples/SlottedBypass.lean
lake env lean -j 1 examples/SlottedHypercube.lean
lake env lean -j 1 verification/SlottedHypercubeAudit.lean
lake env lean -j 1 verification/SlottedHypercubeDependencyAudit.lean
```

The examples include an actual network with external rate greater than one,
all degenerate cases, and the phase-average API. The axiom audit permits only
`propext`, `Classical.choice` and `Quot.sound`. The dependency audit checks
the concrete alignment, physical lifetime, rate, mean and joint-law proofs;
it rejects substitution of a conditional transfer theorem for the completed
network proof.
