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

The current conditional interfaces are not assertions that these obligations
have been proved:

1. Construct the two-sided Poisson external inputs and independent routing
   randomness used by the network.
2. Construct finite-window FIFO/PS packet trajectories and measurable sojourn
   marks, and connect them to the existing indexed event-time definitions.
3. Prove stability under the target load condition: convergence to the same
   stationary law from every admissible initial distribution. The present
   comparison interface assumes coupled almost-sure limits from empty starts;
   this is not yet Walrand's full stability conclusion.
4. Construct the butterfly's stationary marked packet processes, proving their
   time-shift/relabeling properties and finite expected arrival intensity.
5. Connect stationary cut populations with packet-presence accounting.
6. Prove the unit-work PS equilibrium and Poisson-output results, and the
   butterfly ancestry/independence and consecutive-level decomposition lemmas.
7. Prove the expected level-delay increment bound, apply Little's law, and
   identify each switch's mean by butterfly symmetry.

The related open problem that may require a general product-form theorem is
outside the current theorem's scope.
