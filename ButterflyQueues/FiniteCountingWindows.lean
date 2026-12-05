module
public import ButterflyQueues.LCFSDepartureCompleteness

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

namespace ButterflyQueues.FiniteCountingWindows

variable {A : Type*}

/-- Filtering a finite packet list by completion time is restriction of
its departure point measure, with multiplicities preserved. -/
theorem before (list : List A) (f : A → ℝ) (clock : ℝ) :
    FiniteCounting.counting ((list.filter (fun a => decide (f a ≤ clock))).map f) =
      (FiniteCounting.counting (list.map f)).restrict (Iic clock) := by
  classical
  induction list with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons a rest ih =>
    by_cases ha : f a ≤ clock
    · simp only [List.filter_cons, ha, decide_true, ite_true, List.map_cons,
        LCFSChildRelabel.counting_cons, Measure.restrict_add, ih]
      rw [restrict_dirac' measurableSet_Iic]
      simp only [mem_Iic, ha, ite_true]
    · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        LCFSChildRelabel.counting_cons, Measure.restrict_add, ih]
      rw [restrict_dirac' measurableSet_Iic]
      simp only [mem_Iic, ha, ite_false, zero_add]

def natMeasure (f : ℕ → ℝ) : Measure ℝ := Measure.sum (fun n => Measure.dirac (f n))

theorem counting_range (f : ℕ → ℝ) (N : ℕ) :
    FiniteCounting.counting ((List.range N).map f) =
      Measure.sum (fun n : ℕ => if n < N then Measure.dirac (f n) else 0) := by
  unfold FiniteCounting.counting
  apply congrArg Measure.sum
  funext n
  by_cases hn : n < N
  · simp [hn]
  · simp [hn]

/-- A time-restricted infinite departure measure has an exact finite
prefix representation whenever all later identities depart after the cut. -/
theorem nat_prefix (f : ℕ → ℝ) (N : ℕ) (clock : ℝ) (hTail : ∀ n, N ≤ n → clock < f n) :
    (natMeasure f).restrict (Iic clock) =
      (FiniteCounting.counting ((List.range N).map f)).restrict (Iic clock) := by
  rw [counting_range, natMeasure, Measure.restrict_sum _ measurableSet_Iic,
    Measure.restrict_sum _ measurableSet_Iic]
  apply congrArg Measure.sum
  funext n
  by_cases hn : n < N
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, Measure.restrict_zero, restrict_dirac' measurableSet_Iic]
    simp only [mem_Iic, not_le.mpr (hTail n (le_of_not_gt hn)), ite_false]

end ButterflyQueues.FiniteCountingWindows
