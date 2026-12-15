module
public import ButterflyQueues.Queueing.SlottedBypass
public import ButterflyQueues.SlottedHypercubeFifo
set_option linter.style.header false

/-!
Concrete stationary slotted FIFO hypercube bounds under only `λp < 1`.
`SlottedHypercubeFifo.per_edge_bound` gives `ρ/(1-ρ) + 3ρτ/2` per outgoing
directed edge; `per_node_bound` gives `d` times this quantity. Real expectation
and phase-average versions are included. Here `ρ=λp`, unit transmissions
start on a grid with `τ=1/slots`, and straight local transfers are instantaneous.

`certified_per_edge_bound` includes the joint Poisson-source/iid-routing law.
The two-sided construction, arrival-rank alignment, physical lifetimes, FIFO
recurrences and intensity calibration are proved, rather than assumptions.
See `docs/SLOTTED_HYPERCUBE.md`.
-/
