module
public import ButterflyQueues.SlottedBypassRounding
public import ButterflyQueues.SlottedBypassPopulation
public import ButterflyQueues.SlottedHypercubeBounds
public import ButterflyQueues.SlottedBilateralAlignment
set_option linter.style.header false

/-!
Mixed-service slotted coupling foundations. `round_network` and
`physical_batch_coupling` cover empty-start FIFO paths, with unit
transmission and instantaneous local transfer. `mean_population_le`
transfers a supplied stationary rank coupling by Campbell's formula.

The generic mean-transfer theorems in this facade expose their coupling
hypotheses. The completed concrete network application that supplies those
obligations is `ButterflyQueues.Applications.SlottedHypercube`.
-/
