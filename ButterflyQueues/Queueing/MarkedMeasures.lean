module
public import ButterflyQueues.MeasureCampbell

set_option linter.style.header false

/-!
# Optional measure-valued Campbell and Little formulation

`MeasureCampbell.Process` works directly with random marked measures.
Its implementation also contains butterfly corollaries, so this optional
entry point currently imports application dependencies. Use
`Queueing.CampbellLittle` for the enumerated-packet formulation.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
