module
public import ButterflyQueues.PSResidualState
public import Mathlib.Data.Fin.Tuple.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace ButterflyQueues.SymmetricService
open PSResidualState

/-- At population n+1, position i gets this fraction of the server.
In a symmetric queue the same weights specify the insertion position of
an arriving job. These are distinct rules whose equality is essential. -/
structure Discipline where
  share : (n : ℕ) → Fin (n + 1) → ℝ
  nonnegative : ∀ n i, 0 ≤ share n i
  total : ∀ n, ∑ i, share n i = 1

noncomputable def processorSharing : Discipline where
  share n _ := 1 / (n + 1 : ℝ)
  nonnegative _ _ := by positivity
  total n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Last position is the stack top; interruption retains all prior work. -/
def lcfsPreemptiveResume : Discipline where
  share n i := if i = Fin.last n then 1 else 0
  nonnegative n i := by split_ifs <;> norm_num
  total n := by simp

def reflectCoordinates {n : ℕ} (r : Fin n → ℝ) : Fin n → ℝ := fun i => 1 - r i

def flow (discipline : Discipline) (n : ℕ) (r : Fin (n + 1) → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun i => r i - discipline.share n i * t

theorem flow_total (discipline : Discipline) (n : ℕ) (r : Fin (n + 1) → ℝ) (t : ℝ) :
    ∑ i, flow discipline n r t i = (∑ i, r i) - t := by
  simp only [flow, Finset.sum_sub_distrib, ← Finset.sum_mul, discipline.total, one_mul]

theorem flow_reversal (discipline : Discipline) (n : ℕ) (r : Fin (n + 1) → ℝ) (t : ℝ) :
    reflectCoordinates (flow discipline n r t) = flow discipline n (reflectCoordinates r) (-t) := by
  funext i
  simp only [reflectCoordinates, flow]
  ring

theorem insertion_reversal {n : ℕ} (position : Fin (n + 1)) (r : Fin n → ℝ) :
    reflectCoordinates (position.insertNth 1 r) =
      position.insertNth 0 (reflectCoordinates r) := by
  apply Fin.eq_insertNth_iff.mpr
  constructor
  · simp [reflectCoordinates]
  · funext i
    simp [Fin.removeNth, reflectCoordinates]

noncomputable def residualLaw (n : ℕ) : Measure (Fin n → unitInterval) :=
  Measure.infinitePi (fun _ => (volume : Measure unitInterval))

instance (n : ℕ) : IsProbabilityMeasure (residualLaw n) := by unfold residualLaw; infer_instance

/-- Flux entering a population n+1 cell through the face at residual 1. -/
noncomputable def arrivalCurrent (discipline : Discipline) (ρ : unitInterval)
    (n : ℕ) (position : Fin (n + 1)) : Measure (Fin n → unitInterval) :=
  ENNReal.ofReal ((ρ : ℝ) * mass ρ n * discipline.share n position) • residualLaw n

/-- The normal speed through the corresponding residual-0 face is exactly
the position's service share. No exponential service approximation is used. -/
noncomputable def departureCurrent (discipline : Discipline) (ρ : unitInterval)
    (n : ℕ) (position : Fin (n + 1)) : Measure (Fin n → unitInterval) :=
  ENNReal.ofReal (mass ρ (n + 1) * discipline.share n position) • residualLaw n

theorem boundary_current_balance (discipline : Discipline) (ρ : unitInterval)
    (n : ℕ) (position : Fin (n + 1)) :
    arrivalCurrent discipline ρ n position = departureCurrent discipline ρ n position := by
  simp only [arrivalCurrent, departureCurrent, mass_succ]

theorem processorSharing_boundary_current_balance (ρ : unitInterval) (n : ℕ) (i : Fin (n + 1)) :
    arrivalCurrent processorSharing ρ n i = departureCurrent processorSharing ρ n i :=
  boundary_current_balance _ _ _ _

theorem lcfs_boundary_current_balance (ρ : unitInterval) (n : ℕ) (i : Fin (n + 1)) :
    arrivalCurrent lcfsPreemptiveResume ρ n i = departureCurrent lcfsPreemptiveResume ρ n i :=
  boundary_current_balance _ _ _ _

end ButterflyQueues.SymmetricService
