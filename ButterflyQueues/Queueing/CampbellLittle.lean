module
public import ButterflyQueues.Campbell
public import ButterflyQueues.LittleLaw
public import ButterflyQueues.StationaryMarkedTransport

set_option linter.style.header false

/-!
# Campbell's formula, Palm durations, and Little's law

`MarkedCampbell.StationaryPackets` constructs Palm durations from
stationary marked counts with finite time intensity. Its `campbell`
and `little_law` theorems allow trajectory-dependent duration marks.
`LittleLaw.CampbellArrivals.little_law` is a lower-level conditional
interface. The measure-valued formulation is an optional separate import.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
