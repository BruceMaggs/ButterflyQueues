module
public import ButterflyQueues.PSPopulationConservation
public import ButterflyQueues.PSSourceAtWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSFinitePopulationBalance
open PSRegularTrace PSTimedRecords
open LCFSStackReversal (Action elapsed)

def state (left time : ℝ) (μ : Measure ℝ) : State :=
  PSFiniteReconstruction.reconstruct (time - left).toNNReal (PSSourceAtWindows.input left time μ)

/-- Exact count balance between two cuts of a completed physical PS
window, with the state at each cut reconstructed from arrivals alone. -/
theorem window_balance (μ : Bool → Measure ℝ) (L U time : ℝ) (actions : List Action)
    (ha : Evolution [] actions []) (hDuration : (elapsed actions : ℝ) = U - L)
    (hRecords : ∀ side : Bool, (μ side).restrict (Ioc L U) = recordMeasure side L actions)
    (hL : L < 0) (hTime : 0 < time) (hU : time < U)
    (hCut0 : (-L).toNNReal ∉ PSTraceLocation.boundaries actions)
    (hCutT : (time - L).toNNReal ∉ PSTraceLocation.boundaries actions) :
    ((state L 0 (μ true)).length : ENNReal) + μ true (Ioc 0 time) =
      ((state L time (μ true)).length : ENNReal) + μ false (Ioc 0 time) := by
  have hStart (side : Bool) : L ∉ selected side (LCFSTimedReversal.observe L actions) := by
    apply (singleton_zero_iff _ _).mp
    change recordMeasure side L actions {L} = 0
    rw [← hRecords side, Measure.restrict_apply (measurableSet_singleton _)]
    simp
  have hRestrict (side : Bool) (x : ℝ) (hx : x ≤ U) :
      (μ side).restrict (Ioc L x) = (recordMeasure side L actions).restrict (Ioc L x) := by
    have hSub : Ioc L x ⊆ Ioc L U := fun y hy => ⟨hy.1, hy.2.trans hx⟩
    rw [← hRecords side, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hSub]
  have hMass (side : Bool) (x : ℝ) (hx : x ≤ U) :
      μ side (Ioc L x) = recordMeasure side L actions (Ioc L x) := by
    have h := congrArg (fun ν : Measure ℝ => ν univ) (hRestrict side x hx)
    simpa only [Measure.restrict_apply_univ] using h
  have hPrefix (x : ℝ) (hx : L < x) (hxU : x < U)
      (hCut : (x - L).toNNReal ∉ PSTraceLocation.boundaries actions) :
      ((state L x (μ true)).length : ENNReal) + μ false (Ioc L x) = μ true (Ioc L x) := by
    have hSize : ((x - L).toNNReal : ℝ) = x - L := Real.coe_toNNReal _ (sub_nonneg.mpr hx.le)
    have hClock : L + ((x - L).toNNReal : ℝ) = x := by rw [hSize]; ring
    have hPos : 0 < (x - L).toNNReal := by
      apply NNReal.coe_pos.mp
      rw [hSize]
      linarith
    have hLt : (x - L).toNNReal < elapsed actions := by
      apply NNReal.coe_lt_coe.mp
      rw [hSize, hDuration]
      linarith
    have h := PSPopulationConservation.reconstructed_cut_balance ha L (x - L).toNNReal
      hPos hLt hCut hStart
    simp only [hClock] at h
    unfold state PSSourceAtWindows.input
    rw [hRestrict true x hxU.le, hMass false x hxU.le, hMass true x hxU.le]
    exact h
  have h0 := hPrefix 0 hL (hTime.trans hU) (by simpa only [zero_sub] using hCut0)
  have ht := hPrefix time (hL.trans hTime) hU hCutT
  have hSplit (side : Bool) : μ side (Ioc L 0) + μ side (Ioc 0 time) = μ side (Ioc L time) := by
    rw [← measure_union (by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy.1) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hL.le hTime.le]
  have hFinite : μ false (Ioc L 0) ≠ ⊤ := by
    rw [hMass false 0 (hTime.trans hU).le]
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (subset_univ _))
    simp only [recordMeasure, RealRationalCounts.counting_univ]
    exact ENNReal.natCast_lt_top _
  rw [← hSplit true, ← hSplit false, ← h0] at ht
  have hCancel : μ false (Ioc L 0) +
      (((state L time (μ true)).length : ENNReal) + μ false (Ioc 0 time)) =
      μ false (Ioc L 0) +
        (((state L 0 (μ true)).length : ENNReal) + μ true (Ioc 0 time)) := by
    simpa only [add_assoc, add_comm, add_left_comm] using ht
  exact ((ENNReal.add_right_inj hFinite).mp hCancel).symm
end ButterflyQueues.PSFinitePopulationBalance
