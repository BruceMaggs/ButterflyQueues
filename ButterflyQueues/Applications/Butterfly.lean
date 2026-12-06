module
public import ButterflyQueues.CanonicalFifoButterfly
public import ButterflyQueues.FifoButterflyRealBound
public import ButterflyQueues.WalrandStability
public import ButterflyQueues.JourneyPalmMean
public import ButterflyQueues.ButterflyDecomposition
public import ButterflyQueues.MeasureCampbell

set_option linter.style.header false

/-!
# Butterfly network application

`CanonicalFifoButterfly.queue_size_bound`, `real_queue_size_bound`, and
`integrable_population` are the public population results. `WalrandStability`
supplies convergence from finite initial distributions. `JourneyPalmMean`
connects physical packet durations to population means.

The model has two FIFO output queues per switch, deterministic unit work,
independent Poisson external sources, and independent local-arrival routing.
The queue-size proof uses PS as its network comparison discipline.
See `docs/BUTTERFLY.md` for the model and proof map.
-/
