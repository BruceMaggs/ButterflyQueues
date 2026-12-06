module
public import ButterflyQueues.Fifo
public import ButterflyQueues.FifoInitialState
public import ButterflyQueues.TwoSidedFifo
public import ButterflyQueues.FifoRate

set_option linter.style.header false

/-!
# Unit-work FIFO recurrences and two-sided queues

Finite and bilateral FIFO departure recurrences, arrival monotonicity,
and rate results are available under their original namespaces.
`TwoSidedFifo.BackwardStable` is a pathwise condition; stationarity and
convergence require the additional hypotheses in the relevant results.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
