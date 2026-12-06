module
public import ButterflyQueues.BypassWiredPrefixAccounting
public import ButterflyQueues.BypassExtendedSources
public import ButterflyQueues.BypassPrefixAccounting
public import ButterflyQueues.BypassPoissonBoundary
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassFirstStepDecomposition
open Butterfly TailCoupling
variable {d : ℕ}

theorem predecessor_succ (n : ℕ) (hn : n + 1 < d) :
    BypassPoissonBoundary.incomingStage (⟨n + 1, hn⟩ : Fin d) = ⟨n, by omega⟩ := by
  apply Fin.ext
  change (BypassPoissonBoundary.incomingStage (⟨n + 1, hn⟩ : Fin d)).val = n
  have hh := BypassPoissonBoundary.incomingStage_val_of_pos
    (⟨n + 1, hn⟩ : Fin d) (by change 0 < n + 1; omega)
  change (BypassPoissonBoundary.incomingStage (⟨n + 1, hn⟩ : Fin d)).val = (n + 1) - 1 at hh
  exact hh.trans (by omega)

theorem firstMarks_succ (marks : BypassExtendedSources.Routing d) (n : ℕ) (hn : n + 1 < d) :
    BypassExtendedSources.firstMarks marks (⟨n + 1, hn⟩ : Fin d) = marks (⟨n, by omega⟩ : Fin d).succ := by
  funext v i
  simp only [BypassExtendedSources.firstMarks, FirstLevelSourceLaw.positiveRouting,
    StationaryRouting.shiftFamily, StationaryRouting.shift]
  simp

def tailInputs (hd : 0 < d) (external : Inputs d) (marks : BypassExtendedSources.Routing d) : Inputs d :=
  BypassLayerAccounting.incoming (BypassPoissonBoundary.incomingStage ⟨0, hd⟩)
    external (BypassExtendedSources.firstMarks marks ⟨0, hd⟩)

theorem arrivals_tail (external : Inputs d) (marks : BypassExtendedSources.Routing d)
    (n : ℕ) (hn : n + 1 ≤ d) :
    BypassWiredPrefixAccounting.arrivals BypassPoissonBoundary.incomingStage external
      (BypassExtendedSources.firstMarks marks) (n + 1) hn =
    BypassPrefixAccounting.arrivals (tailInputs (by omega) external marks)
      (fun s : Fin d => marks s.succ) n (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BypassWiredPrefixAccounting.arrivals_succ, predecessor_succ, firstMarks_succ,
      ih (by omega), BypassPrefixAccounting.arrivals_succ]

/-- Changing the first outgoing bit to the last bit leaves the remaining
FIFO tail in its usual 0,1,... stage order. The extra fresh routing slot
keeps the tail's complete iid routing array available. -/
theorem prefix_tail (external : Inputs d) (marks : BypassExtendedSources.Routing d)
    (t : ℝ) (n : ℕ) (hn : n + 1 ≤ d) :
    BypassWiredPrefixAccounting.prefixPopulation BypassPoissonBoundary.incomingStage external
      (BypassExtendedSources.firstMarks marks) t (n + 1) hn =
      BypassLayerAccounting.population external (BypassExtendedSources.firstMarks marks ⟨0, by omega⟩) t +
      BypassPrefixAccounting.prefixPopulation (tailInputs (by omega) external marks)
        (fun s : Fin d => marks s.succ) t n (by omega) := by
  induction n with
  | zero => simp [BypassWiredPrefixAccounting.prefixPopulation, BypassPrefixAccounting.prefixPopulation,
      BypassWiredPrefixAccounting.arrivals]
  | succ n ih =>
    rw [BypassWiredPrefixAccounting.prefixPopulation, ih (by omega), arrivals_tail,
      firstMarks_succ, BypassPrefixAccounting.prefixPopulation, add_assoc]

end ButterflyQueues.BypassFirstStepDecomposition
