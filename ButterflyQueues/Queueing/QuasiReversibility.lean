module
public import ButterflyQueues.QuasiReversibleNode

set_option linter.style.header false

/-!
# Discipline-independent stationary queue interface

`QuasiReversibleNode.Queue`, `CertifiedQueue`, and `MeanBound` are the
reusable interfaces. Certification constructors prove the output and
independence properties from explicit time-reversal hypotheses.
Concrete PS and LCFS-PR instances have separate entry points.

This public entry point preserves existing declaration names.
See `docs/THEOREMS.md` for assumptions and implementation links.
-/
