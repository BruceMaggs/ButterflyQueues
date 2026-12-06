module
public import ButterflyQueues.Queueing.QuasiReversibility
public import ButterflyQueues.Queueing.ProcessorSharing
public import ButterflyQueues.Queueing.LCFSPreemptiveResume
public import ButterflyQueues.Queueing.FIFO
public import ButterflyQueues.Queueing.Stationarity
public import ButterflyQueues.Queueing.PointProcesses
public import ButterflyQueues.Queueing.CampbellLittle
public import ButterflyQueues.Queueing.DeterministicComparison
public import ButterflyQueues.Queueing.Comparison

set_option linter.style.header false

/-!
# Reusable queueing theory

Convenience import for the core queueing entry points. Prefer a focused
import when reusing a single topic. The optional measure-valued Campbell
formulation is `ButterflyQueues.Queueing.MarkedMeasures`; the butterfly
application is `ButterflyQueues.Applications.Butterfly`.
-/
