module
public import ButterflyQueues.EquilibriumExponential
public import ButterflyQueues.PoissonSourceDecoder
public import ButterflyQueues.PoissonFutureStream
public import ButterflyQueues.PoissonMergeFamily
public import ButterflyQueues.RoutedPoissonSourceLaw
public import ButterflyQueues.RoutedPoissonLayerLaw

set_option linter.style.header false

/-!
# Two-sided Poisson sources, merging, and independent routing

The source laws are real-time point measures. Merging and thinning
results identify joint laws, retaining the independence hypotheses.
Separate Poisson marginals alone do not supply a Poisson merge law.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
