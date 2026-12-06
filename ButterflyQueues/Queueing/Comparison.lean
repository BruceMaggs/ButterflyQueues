module
public import ButterflyQueues.FifoPSPopulation
public import ButterflyQueues.FifoPSFutureComparison
public import ButterflyQueues.PSStationaryTails
public import ButterflyQueues.PSVirtualFifoComparison

set_option linter.style.header false

/-!
# Concrete FIFO versus processor-sharing comparisons

These results use the constructed PS queue.
`PSStationaryTails.fifo_le_replay` removes a finite initial output
segment before comparing departure ranks with empty-start FIFO.
Read the theorem statement before inferring a tagged-packet comparison.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
