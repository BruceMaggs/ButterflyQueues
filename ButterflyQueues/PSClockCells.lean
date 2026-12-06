module
public import ButterflyQueues.PSVirtualClock
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Determinant
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace ButterflyQueues.PSClockCells
open PSVirtualClock
abbrev Space (m : ℕ) := Fin m → ℝ
abbrev Code (m : ℕ) := Fin m → Option (Fin m) → Bool

def span {m : ℕ} (x : Space m) (i : Fin m) : Option (Fin m) → ℝ
  | none => x i
  | some j => x i - x j

def cell {m : ℕ} (p : Code m) : Set (Space m) :=
  {x | ∀ i j, span x i j < 1 ↔ p i j = true}

def coordinate {m : ℕ} (i : Fin m) : Space m →L[ℝ] ℝ := ContinuousLinearMap.proj i

def row {m : ℕ} (p : Code m) (i : Fin m) : Space m →L[ℝ] ℝ :=
  (if p i none then coordinate i else 0) +
    ∑ j : Fin m with j < i, if p i (some j) then coordinate i - coordinate j else 0

def derivative {m : ℕ} (p : Code m) : Space m →L[ℝ] Space m := ContinuousLinearMap.pi (row p)

def offset {m : ℕ} (p : Code m) : Space m := fun i =>
  (if p i none then 0 else 1) + ∑ j : Fin m with j < i, if p i (some j) then 0 else 1

def affine {m : ℕ} (p : Code m) (x : Space m) : Space m := derivative p x + offset p

theorem min_cell {m : ℕ} {p : Code m} {x : Space m} (hx : x ∈ cell p) (i : Fin m) (j : Option (Fin m)) :
    min 1 (span x i j) = (if p i j then span x i j else 0) + (if p i j then 0 else 1) := by
  have h := hx i j
  cases hp : p i j with
  | false =>
      have hh : ¬span x i j < 1 := by simpa only [hp, Bool.false_eq_true, iff_false] using h
      simp only [hp, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact min_eq_left (le_of_not_gt hh)
  | true =>
      have hh : span x i j < 1 := by simpa only [hp, iff_true] using h
      simp only [hp, ↓reduceIte, add_zero]
      exact min_eq_right hh.le

/-- Each fixed active-set cell has an explicit affine physical clock map,
even on the cell's service-boundary faces. -/
theorem physical_eq_affine {m : ℕ} {p : Code m} {x : Space m} (hx : x ∈ cell p) : physical x = affine p x := by
  classical
  funext i
  have hRoot := min_cell hx i none
  have hEach (j : Fin m) := min_cell hx i (some j)
  simp only [span] at hRoot hEach
  have hRootEval : ((if p i none then (coordinate i : Space m →L[ℝ] ℝ) else 0) x) =
      (if p i none then x i else 0) := by cases hp : p i none <;> simp [hp, coordinate]
  have hTermEval : ∀ j : Fin m,
      ((if p i (some j) then (coordinate i - coordinate j : Space m →L[ℝ] ℝ) else 0) x) =
        (if p i (some j) then x i - x j else 0) := by intro j; cases hp : p i (some j) <;> simp [hp, coordinate]
  simp only [physical, affine, derivative, row, offset, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.zero_apply, Pi.add_apply]
  rw [hRoot]
  simp_rw [hEach]
  rw [Finset.sum_add_distrib, hRootEval]
  simp_rw [hTermEval]
  ring

theorem affine_hasFDerivAt {m : ℕ} (p : Code m) (x : Space m) :
    HasFDerivAt (affine p) (derivative p) x := by
  change HasFDerivAt (fun y : Space m => derivative p y + offset p) (derivative p) x
  with_reducible exact (derivative p).hasFDerivAt.add_const (offset p)

/-- Differentiation within each affine cell avoids any assumption of
global differentiability at ties between service boundaries. -/
theorem physical_hasFDerivWithinAt {m : ℕ} {p : Code m} {s : Set (Space m)}
    (hSubset : s ⊆ cell p) {x : Space m} (hx : x ∈ s) :
    HasFDerivWithinAt physical (derivative p) s x := by
  apply (affine_hasFDerivAt p x).hasFDerivWithinAt.congr
  · intro y hy
    exact physical_eq_affine (hSubset hy)
  · exact physical_eq_affine (hSubset hx)

theorem measurableSet_cell {m : ℕ} (p : Code m) : MeasurableSet (cell p) := by
  simp only [cell, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  have hs : Measurable (fun x : Space m => span x i j) := by cases j <;> unfold span <;> fun_prop
  cases hp : p i j with
  | false => simpa only [hp, Bool.false_eq_true, iff_false, Set.compl_ofPred] using (measurableSet_lt hs measurable_const).compl
  | true => simpa only [hp, iff_true] using (measurableSet_lt hs measurable_const)

theorem exists_cell {m : ℕ} (x : Space m) : ∃ p : Code m, x ∈ cell p := by
  classical
  exact ⟨(fun i j => decide (span x i j < 1)), by simp [cell]⟩

theorem cells_disjoint {m : ℕ} : Pairwise (fun p q : Code m => Disjoint (cell p) (cell q)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hpq
  funext i j
  have hh : (p i j = true) ↔ (q i j = true) := (hx i j).symm.trans (hy i j)
  cases hpi : p i j <;> cases hqi : q i j <;> simp_all
end ButterflyQueues.PSClockCells