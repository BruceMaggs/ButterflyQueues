module
public import ButterflyQueues.LCFSQuasiReversibility
public import ButterflyQueues.LCFSPopulationMean

set_option linter.style.header false

/-!
# Stationary LCFS with preemption and resume

Use `LCFSQuasiReversibility.certifiedStable` and
`LCFSPopulationMean.meanBoundStable` for nonnegative rates below one.
The concrete construction has deterministic unit-work jobs, one server,
and one customer class. The positive-rate exact mean is
`LCFSPopulationMean.joint_population_mean`.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
