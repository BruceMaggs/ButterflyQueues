module
public import ButterflyQueues.ServiceComparison
public import ButterflyQueues.Routing
public import ButterflyQueues.Merge

set_option linter.style.header false

/-!
# Deterministic unit-service departure comparisons

`UnitServiceTrace.fifoDeparture_le` compares FIFO with any feasible
unit-work, unit-capacity trace. `ProcessorSharingTrace` is a trace
specification. Concrete stationary PS comparisons have their own import.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
