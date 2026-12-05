module
public import ButterflyQueues.ExponentialVoidLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.OrderedSourceCounts
open ExponentialIndependentIncrements

def window (grid : ℕ → ℝ) (n : ℕ) : Set ℝ := Set.Ioo (grid n) (grid (n + 1))

theorem measurableSet_window (grid : ℕ → ℝ) (n : ℕ) : MeasurableSet (window grid n) := measurableSet_Ioo

/-- Counts in any finite collection of ordered open grid intervals are
mutually independent. This is stronger than pairwise independence. -/
theorem counts_independent {rate : ℝ≥0} (hr : 0 < rate) (grid : ℕ → ℝ) (hGrid : Monotone grid) :
    iIndepFun (fun n => fun events : Measure ℝ => events (window grid n))
      (EquilibriumExponential.sourceLaw rate) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro sets hSets
    have := EquilibriumExponential.sourceLaw_probability rate
    simp
  | insert n S hLess ih =>
    intro sets hSets
    have hn : n ∉ S := fun hn => Nat.lt_irrefl n (hLess n hn)
    have hPrev (i : ℕ) (hi : i ∈ S) : MeasurableSet (sets i) := hSets i (Finset.mem_insert_of_mem hi)
    let E : Set (Measure ℝ) := ⋂ i ∈ S, (fun events : Measure ℝ => events (window grid i)) ⁻¹' sets i
    let R : Set (Measure ℝ) := (fun events : Measure ℝ => events (window grid n)) ⁻¹' sets n
    have hE : MeasurableSet E :=
      MeasurableSet.biInter S.countable_toSet (fun i hi =>
        (hPrev i hi).preimage (Measure.measurable_coe (measurableSet_window grid i)))
    have hR : MeasurableSet R := (hSets n (Finset.mem_insert_self n S)).preimage
      (Measure.measurable_coe (measurableSet_window grid n))
    have hBefore : before (grid n) ⁻¹' E = E := by
      ext events
      simp only [E, Set.mem_preimage, Set.mem_iInter]
      have hCount (i : ℕ) (hi : i ∈ S) :
          (before (grid n) events) (window grid i) = events (window grid i) := by
        have hSub : window grid i ⊆ Set.Iio (grid n) := fun _ hx =>
          hx.2.trans_le (hGrid (Nat.succ_le_of_lt (hLess i hi)))
        rw [before, Measure.restrict_apply (measurableSet_window grid i), Set.inter_eq_left.mpr hSub]
      constructor <;> intro h i hi <;> simpa only [hCount i hi] using h i hi
    have hAfter : after (grid n) ⁻¹' R = R := by
      ext events
      have hSub : window grid n ⊆ Set.Ioi (grid n) := fun _ hx => hx.1
      change (after (grid n) events (window grid n) ∈ sets n) ↔ (events (window grid n) ∈ sets n)
      rw [after, Measure.restrict_apply (measurableSet_window grid n), Set.inter_eq_left.mpr hSub]
    have hFactor := (source_restrictions_independent hr (grid n)).measure_inter_preimage_eq_mul E R hE hR
    rw [hBefore, hAfter] at hFactor
    have hJoint : (⋂ i ∈ (insert n S : Finset ℕ), (fun events : Measure ℝ => events (window grid i)) ⁻¹' sets i) =
        R ∩ E := by
      ext events
      simp only [E, R, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert, forall_eq_or_imp]
    rw [hJoint, Finset.prod_insert hn]
    rw [Set.inter_comm, hFactor, ih hPrev]
    exact mul_comm _ _

end ButterflyQueues.OrderedSourceCounts
