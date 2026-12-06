module
public import ButterflyQueues.PSQuasiReversibility
public import ButterflyQueues.PSPopulationMean
public import ButterflyQueues.PSStablePaths

set_option linter.style.header false

/-!
# Stationary processor sharing with deterministic unit-work jobs

Use `PSQuasiReversibility.certifiedStable` at any nonnegative rate below
one. `PSPopulationMean.population_mean` gives the exact positive-rate
mean, and `meanBoundStable` includes zero traffic. The state is the full
causal residual list. These concrete results assume one server and one
customer class; they do not establish arbitrary service-time laws.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
