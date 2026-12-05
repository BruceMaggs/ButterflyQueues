module
public import ButterflyQueues.LCFSChildRelabel
public import Mathlib.Data.List.Sort

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace ButterflyQueues.FiniteCountingUniqueness

variable {E : Type*} [MeasurableSpace E] [Inhabited E] [MeasurableSingletonClass E]

theorem singleton_count [DecidableEq E] (list : List E) (x : E) :
    FiniteCounting.counting list {x} = (list.count x : ℝ≥0∞) := by
  classical
  induction list with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons y rest ih =>
    rw [LCFSChildRelabel.counting_cons, add_apply, ih]
    by_cases h : y = x
    · subst y
      simp [Measure.dirac_apply', add_comm]
    · simp [Measure.dirac_apply', h]

theorem perm_of_counting_eq {left right : List E}
    (h : FiniteCounting.counting left = FiniteCounting.counting right) : left.Perm right := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  have hc := congrArg (fun μ : Measure E => μ {x}) h
  rw [singleton_count, singleton_count] at hc
  exact_mod_cast hc

theorem sorted_eq_of_counting_eq [LinearOrder E] {left right : List E}
    (hLeft : left.SortedLE) (hRight : right.SortedLE)
    (h : FiniteCounting.counting left = FiniteCounting.counting right) : left = right :=
  (perm_of_counting_eq h).eq_of_sortedLE hLeft hRight

end ButterflyQueues.FiniteCountingUniqueness
