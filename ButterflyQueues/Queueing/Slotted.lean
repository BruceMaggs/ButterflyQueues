module
public import ButterflyQueues.SlottedTime
public import ButterflyQueues.SlottedPoissonBatches
public import ButterflyQueues.SlottedMarkedPopulation
public import ButterflyQueues.SlottedMeanBounds
set_option linter.style.header false
/-!
# Slotted-time queueing support

Clock rounding, physical FIFO grid alignment, actual Poisson batch laws,
stationary marked-population calculations, and the paper's prefix subtraction.
The completed network application is available through
`ButterflyQueues.Applications.SlottedButterfly`.
See `docs/SLOTTED_TIME.md` for the model and proof map.
-/

