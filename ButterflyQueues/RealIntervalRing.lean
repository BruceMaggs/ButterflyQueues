module
public import ButterflyQueues.SourceIntervalUnions
public import Mathlib.MeasureTheory.Measure.MeasuredSets

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal symmDiff Topology
noncomputable section

namespace ButterflyQueues.RealIntervalRing

def intervals : Set (Set ℝ) := {s | ∃ a b, a ≤ b ∧ s = Ioc a b}
def ring : Set (Set ℝ) := supClosure intervals

theorem semiring : IsSetSemiring intervals := IsSetSemiring.Ioc

theorem isRing : IsSetRing ring := semiring.isSetRing_supClosure

theorem interval_mem (a b : ℝ) : Ioc a b ∈ ring :=
  subset_supClosure ⟨a, max a b, le_max_left _ _, by grind⟩

theorem measurable_of_mem {s : Set ℝ} (hs : s ∈ ring) : MeasurableSet s := by
  have hLe : MeasurableSpace.generateFrom intervals ≤ (inferInstance : MeasurableSpace ℝ) := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  exact hLe _ (measurableSet_generateFrom_of_mem_supClosure hs)

theorem generates : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom intervals := by
  change borel ℝ = _
  rw [borel_eq_generateFrom_Ioc_le ℝ]
  congr 1
  ext s
  simp only [intervals, mem_ofPred_eq]
  constructor <;> rintro ⟨a, b, hab, hEq⟩ <;> exact ⟨a, b, hab, hEq.symm⟩

def window (n : ℕ) : Set ℝ := Ioc (-(n : ℝ)) n

theorem window_mem (n : ℕ) : window n ∈ ring := interval_mem _ _
theorem measurableSet_window (n : ℕ) : MeasurableSet (window n) := measurableSet_Ioc

theorem window_monotone : Monotone window := by
  intro m n hmn
  exact Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)

theorem windows_cover : (⋃ n, window n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  apply mem_iUnion.mpr
  refine ⟨n, ?_, ?_⟩
  · have := neg_abs_le x; linarith
  · exact (le_abs_self x).trans hn.le


/-- The finite-measure approximation theorem specialized to the interval ring. -/
theorem exists_approx_finite_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ ring, μ (t ∆ s) < ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring semiring ?_ generates hs hε
  refine ⟨range window, countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨-(n : ℝ), n, by have := Nat.cast_nonneg (α := ℝ) n; linarith, rfl⟩
  · rw [sUnion_range, windows_cover, compl_univ, measure_empty]

theorem window_volume_ne_top (n : ℕ) : volume (window n) ≠ ⊤ := by
  rw [window, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

/-- Removing a growing bounded window leaves vanishing volume in every
finite-volume Borel set. -/
theorem tail_tendsto {s : Set ℝ} (hs : MeasurableSet s) (hFin : volume s ≠ ⊤) :
    Tendsto (fun n => volume (s \ window n)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop
    (μ := (volume : Measure ℝ)) (s := fun n => s \ window n)
    (fun n => (hs.diff (measurableSet_window n)).nullMeasurableSet)
    (fun m n hmn => sdiff_subset_sdiff_right (window_monotone hmn))
    ⟨0, ne_top_of_le_ne_top hFin (measure_mono sdiff_subset)⟩
  have hEmpty : (⋂ n, s \ window n) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro hx
    have hxCover : x ∈ ⋃ n, window n := by rw [windows_cover]; trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxCover
    exact (hx n).2 hn
  change Tendsto (fun n => volume (s \ window n)) atTop _ at h
  simpa only [hEmpty, measure_empty] using h

/-- Every finite-volume Borel set on the whole real line can be
approximated in Lebesgue symmetric difference by the interval ring. -/
theorem exists_approx {s : Set ℝ} (hs : MeasurableSet s) (hFin : volume s ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ t ∈ ring, volume (t ∆ s) < ε := by
  have hHalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn⟩ := ((tail_tendsto hs hFin).eventually_lt_const hHalf).exists
  let μ : Measure ℝ := volume.restrict (window n)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (window_volume_ne_top n)
  obtain ⟨t, ht, hApprox⟩ := exists_approx_finite_measure μ hs hHalf
  refine ⟨t ∩ window n, isRing.inter_mem ht (window_mem n), ?_⟩
  have hLocal : volume ((t ∩ window n) ∆ (s ∩ window n)) < ε / 2 := by
    rw [← inter_symmDiff_distrib_right]
    exact (Measure.restrict_apply ((measurable_of_mem ht).symmDiff hs)).symm ▸ hApprox
  have hTail : volume ((s ∩ window n) ∆ s) < ε / 2 := by
    have hEq : (s ∩ window n) ∆ s = s \ window n := by
      ext x
      simp only [mem_symmDiff, mem_inter_iff, Set.mem_sdiff]
      tauto
    rwa [hEq]
  calc
    volume ((t ∩ window n) ∆ s) ≤
        volume ((t ∩ window n) ∆ (s ∩ window n)) + volume ((s ∩ window n) ∆ s) :=
      measure_symmDiff_le _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hLocal hTail
    _ = ε := ENNReal.add_halves ε
end ButterflyQueues.RealIntervalRing
