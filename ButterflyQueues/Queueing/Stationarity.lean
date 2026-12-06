module
public import ButterflyQueues.Loynes
public import ButterflyQueues.CycleStationarity
public import ButterflyQueues.CycleReversal
public import ButterflyQueues.CycleLawTransport

set_option linter.style.header false

/-!
# Reflected workloads and stationary cycle constructions

The Loynes results are general workload results with explicit drift
and stationarity premises. `workload_tendstoInDistribution` concerns
arrival-epoch workloads. The continuous-time butterfly stability
theorem is exposed separately by `Applications.Butterfly`.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
