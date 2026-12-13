module
public import ButterflyQueues.Queueing.Slotted
public import ButterflyQueues.SlottedFifoButterfly
public import ButterflyQueues.SlottedSourceProvenance
public import ButterflyQueues.SlottedPhysicalService
public import ButterflyQueues.SlottedBoundaryLaw
set_option linter.style.header false
/-!
# Slotted FIFO butterfly application

`SlottedFifoButterfly.queue_size_bound` is the unconditional per-switch
stationary population bound with asynchronous Poisson external arrivals,
unit service, and slot width `1/m` for a positive integer `m`.
The canonical process includes zero rate and deterministic routing endpoints.
`certified_queue_size_bound` pairs the bound with the full joint source and
routing law. `System.stationary` gives joint whole-slot stationarity.
See `docs/SLOTTED_TIME.md` for the physical record and proof map.
-/

