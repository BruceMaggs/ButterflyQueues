module
public import ButterflyQueues.NativePacketOutputs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.AlmostSureMeasureIdentity
variable {α : Type*} [MeasurableSpace α] {P : Measure α}

/-- Upgrade equality of every measurable-region count almost surely to
one almost-sure equality of entire real-time random measures. Local finite
counts avoid an invalid measurable-equality assumption on all measures. -/
theorem real_measures_ae_eq (f g : α → Measure ℝ)
    (hCounts : ∀ s, MeasurableSet s → ∀ᵐ a ∂P, f a s = g a s)
    (hFinite : ∀ n : ℕ, ∀ᵐ a ∂P, f a (Set.Ioc (-(n : ℝ)) (n : ℝ)) ≠ ⊤) :
    f =ᵐ[P] g := by
  let windows : ℕ → Set ℝ := fun n => Set.Ioc (-(n : ℝ)) (n : ℝ)
  have hWindow (n : ℕ) : ∀ᵐ a ∂P, (f a).restrict (windows n) = (g a).restrict (windows n) := by
    have hW : MeasurableSet (windows n) := measurableSet_Ioc
    have hAll : ∀ᵐ a ∂P, ∀ ⦃t : Set ℝ⦄, MeasurableSet t →
        (f a).restrict (windows n) t = (g a).restrict (windows n) t := by
      apply MeasurableSpace.ae_induction_on_inter Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
      · simp
      · simp only [iUnion_singleton_eq_range, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
        exact ae_all_iff.mpr (fun q : ℚ => by
          filter_upwards [hCounts (Set.Iic (q : ℝ) ∩ windows n) (measurableSet_Iic.inter hW)] with a ha
          simpa only [Measure.restrict_apply measurableSet_Iic] using ha)
      · filter_upwards [hFinite n, hCounts (windows n) hW] with a hFin hEq t ht hEqT
        have hFin' : g a (windows n) ≠ ⊤ := hEq ▸ hFin
        have hTotal : (f a).restrict (windows n) Set.univ = (g a).restrict (windows n) Set.univ := by
          simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hEq
        have hFt : (f a).restrict (windows n) t ≠ ⊤ :=
          ne_top_of_le_ne_top (by simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hFin)
            (measure_mono (Set.subset_univ t))
        have hGt : (g a).restrict (windows n) t ≠ ⊤ :=
          ne_top_of_le_ne_top (by simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hFin')
            (measure_mono (Set.subset_univ t))
        rw [measure_compl ht hFt, hEqT, hTotal, measure_compl ht hGt]
      · refine Eventually.of_forall (fun a sets hDisjoint hMeas hEq => ?_)
        rw [measure_iUnion hDisjoint hMeas, measure_iUnion hDisjoint hMeas]
        exact tsum_congr hEq
    filter_upwards [hAll] with a ha
    ext s hs
    exact ha hs
  filter_upwards [ae_all_iff.mpr hWindow] with a ha
  have hUnion : (⋃ n, windows n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| + 1)
    apply Set.mem_iUnion.mpr
    exact ⟨n, by change -(n : ℝ) < t ∧ t ≤ (n : ℝ); constructor <;> linarith [le_abs_self t, neg_abs_le t]⟩
  have hEq := Measure.restrict_iUnion_congr.mpr ha
  simpa only [hUnion, Measure.restrict_univ] using hEq

theorem stream_count_finite (a : TwoSidedMerge.Stream) (lo hi : ℝ) :
    TwoSidedMerge.countingMeasure a (Set.Ioc lo hi) ≠ ⊤ := by
  classical
  have hFinite : Set.Finite {i | a.time i ∈ Set.Ioc lo hi} :=
    (a.locallyFinite lo hi).subset (fun _ hi => ⟨hi.1.le, hi.2⟩)
  rw [TwoSidedMerge.countingMeasure, Measure.sum_apply _ measurableSet_Ioc,
    tsum_eq_sum (s := hFinite.toFinset) (fun i hiNot => by
      have hNot : a.time i ∉ Set.Ioc lo hi := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hiNot
      rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_notMem hNot])]
  exact ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top (Measure.dirac (a.time i)) _)

/-- Whole-measure version of the native physical packet/output identity,
with a single exceptional null set for all measurable observation regions. -/
theorem native_output_measures {d : ℕ} {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n < d) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.measure,
      ∀ v port, TwoSidedMerge.countingMeasure
        ((NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.input.output sample v port) =
        ((StationaryPacketHistory.native hr hp hp' hLoad n hn).events sample n (v, port)).map MarkedCampbell.departureEpoch := by
  rw [ae_all_iff]
  intro v
  rw [ae_all_iff]
  intro port
  apply real_measures_ae_eq
  · intro s hs
    filter_upwards [NativePacketOutputs.native_last_output_identity hr hp hp' hLoad n hn s hs] with sample hSample
    exact hSample v port
  · intro m
    exact Eventually.of_forall (fun sample => stream_count_finite _ _ _)
end ButterflyQueues.AlmostSureMeasureIdentity