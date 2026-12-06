module
public import ButterflyQueues.PSRawCycles
public import ButterflyQueues.LCFSTraceSupport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSPacketSupport
open PSVirtualLifetimes

theorem clip_monotone : Monotone clip := fun _ _ h => min_le_min_left _ (max_le_max_left _ h)
theorem clock_monotone {n : ℕ} (b : Fin n → ℝ) : Monotone (clock b) := by
  intro s t h
  exact Finset.sum_le_sum (fun i _ => clip_monotone (sub_le_sub_right h _))
theorem clock_nonnegative {n : ℕ} (b : Fin n → ℝ) (t : ℝ) : 0 ≤ clock b t :=
  Finset.sum_nonneg (fun i _ => clip_nonneg _)
theorem clock_upper {n : ℕ} (b : Fin n → ℝ) (t : ℝ) : clock b t ≤ n := by
  calc
    clock b t ≤ ∑ i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => clip_le_one _)
    _ = n := by simp

theorem lifetime_positive {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : arrival b i < departure b i := by
  unfold arrival departure clock
  apply Finset.sum_lt_sum
  · intro j _
    exact clip_monotone (by linarith : b i - b j ≤ b i + 1 - b j)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [clip]

theorem vector_supported {n : ℕ} (b : Fin n → ℝ) :
    LCFSTraceSupport.Supported (PSBusyTraceValidity.finiteTrace b) := by
  change (PSBusyTrace.points (fun i => (arrival b i, departure b i))) (LCFSTraceSupport.outside n) = 0
  rw [PSBusyTrace.points, Measure.sum_apply _ (LCFSTraceSupport.measurableSet_outside n)]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  have hAvoid : (arrival b i, departure b i) ∉ LCFSTraceSupport.outside n :=
    not_not.mpr ⟨clock_nonnegative b _, lifetime_positive b i, clock_upper b _⟩
  rw [Measure.dirac_apply' _ (LCFSTraceSupport.measurableSet_outside n), Set.indicator_of_notMem hAvoid]

theorem raw_supported (raw : PSRawBusy.Raw) : LCFSTraceSupport.Supported (PSRawBusy.record raw) := by
  cases raw with
  | inl x =>
      change Measure.dirac ((0 : ℝ), (1 : ℝ)) (LCFSTraceSupport.outside 1) = 0
      rw [Measure.dirac_apply' _ (LCFSTraceSupport.measurableSet_outside 1)]
      simp [LCFSTraceSupport.outside]
  | inr data => exact vector_supported (PSVirtualPatternPaths.births data.1 data.2)

theorem raw_finite (raw : PSRawBusy.Raw) : IsFiniteMeasure (PSRawBusy.record raw).2 := by
  cases raw with
  | inl x => change IsFiniteMeasure (Measure.dirac ((0 : ℝ), (1 : ℝ))); infer_instance
  | inr data => exact PSBusyTrace.points_finite _
end ButterflyQueues.PSPacketSupport