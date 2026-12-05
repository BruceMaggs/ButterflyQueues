module
public import ButterflyQueues.SourceCountApproximation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal symmDiff Topology
noncomputable section

namespace ButterflyQueues.DisjointRegionApproximation

/-- Disjointization of approximating regions introduces errors only
where at least one original region was approximated incorrectly. -/
theorem error_subset {k : ℕ} (s t : Fin k → Set ℝ)
    (hDisj : Pairwise (fun i j => Disjoint (s i) (s j))) (j : Fin k) :
    disjointed t j ∆ s j ⊆ ⋃ i, t i ∆ s i := by
  intro x hx
  by_contra hOut
  have hAgree (i : Fin k) : x ∈ t i ↔ x ∈ s i := by
    have hi : x ∉ t i ∆ s i := fun h => hOut (mem_iUnion.mpr ⟨i, h⟩)
    simp only [mem_symmDiff, not_or, not_and] at hi
    tauto
  have hDisjointed : x ∈ disjointed t j ↔ x ∈ s j := by
    rw [disjointed_eq_inter_compl]
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff, hAgree]
    constructor
    · exact And.left
    · intro hxj
      refine ⟨hxj, ?_⟩
      intro i hij hxi
      exact Set.disjoint_left.mp (hDisj (ne_of_lt hij)) hxi hxj
  simp only [mem_symmDiff] at hx
  tauto

/-- Simultaneous disjoint interval-ring approximations with summable
volume errors and convergence of every region's volume. -/
theorem exists_sequence {k : ℕ} (s : Fin k → Set ℝ) (hs : ∀ j, MeasurableSet (s j))
    (hFin : ∀ j, volume (s j) ≠ ⊤)
    (hDisj : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ∃ t : ℕ → Fin k → Set ℝ,
      (∀ n j, t n j ∈ RealIntervalRing.ring) ∧
      (∀ n, Pairwise (fun i j => Disjoint (t n i) (t n j))) ∧
      (∀ j, (∑' n, volume (t n j ∆ s j)) ≠ ⊤) ∧
      (∀ j, Tendsto (fun n => volume (t n j)) atTop (𝓝 (volume (s j)))) := by
  classical
  have hEps (n : ℕ) : 0 < (1 / 2 : ℝ≥0∞) ^ n := ENNReal.pow_pos (by norm_num) n
  choose raw hRaw hErr using (fun n j => RealIntervalRing.exists_approx (hs j) (hFin j) (hEps n))
  let t (n : ℕ) := disjointed (raw n)
  have hRing (n : ℕ) (j : Fin k) : t n j ∈ RealIntervalRing.ring :=
    RealIntervalRing.isRing.disjointed_mem (hRaw n) j
  have hBound (n : ℕ) (j : Fin k) : volume (t n j ∆ s j) ≤ (k : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by
    calc
      volume (t n j ∆ s j) ≤ volume (⋃ i, raw n i ∆ s i) :=
        measure_mono (error_subset s (raw n) hDisj j)
      _ ≤ ∑ i, volume (raw n i ∆ s i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin k, (1 / 2 : ℝ≥0∞) ^ n := Finset.sum_le_sum (fun i _ => (hErr n i).le)
      _ = _ := by simp [nsmul_eq_mul]
  have hSumGeom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    norm_num
  have hSummable (j : Fin k) : (∑' n, volume (t n j ∆ s j)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := (k : ℝ≥0∞)) (by simp) hSumGeom)
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (fun n => hBound n j)
  have hPow : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hUpper : Tendsto (fun n : ℕ => (k : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hPow (Or.inr (by simp : (k : ℝ≥0∞) ≠ ⊤))
  refine ⟨t, hRing, fun n => disjoint_disjointed (raw n), hSummable, ?_⟩
  intro j
  have hDiff : Tendsto (fun n => volume (t n j ∆ s j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ => bot_le) (fun n => hBound n j)
  let : PseudoEMetricSpace {s : Set ℝ // MeasurableSet s} :=
    MeasureTheory.instPseudoEMetricSpaceMeasuredSets (μ := (volume : Measure ℝ))
  have hSets : Tendsto (fun n => (⟨t n j, RealIntervalRing.measurable_of_mem (hRing n j)⟩ : MeasuredSets (volume : Measure ℝ)))
      atTop (𝓝 (⟨s j, hs j⟩ : MeasuredSets (volume : Measure ℝ))) := (tendsto_iff_edist_tendsto_0 (α := MeasuredSets (volume : Measure ℝ))).mpr hDiff
  exact (MeasuredSets.continuous_measure (μ := (volume : Measure ℝ))).tendsto _ |>.comp hSets

/-- The approximations additionally give almost-sure eventual exact
agreement of all counts of the actual source. -/
theorem exists_source_sequence {rate : ℝ≥0} (hr : 0 < rate) {k : ℕ}
    (s : Fin k → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) (hFin : ∀ j, volume (s j) ≠ ⊤)
    (hDisj : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ∃ t : ℕ → Fin k → Set ℝ,
      (∀ n j, t n j ∈ RealIntervalRing.ring) ∧
      (∀ n, Pairwise (fun i j => Disjoint (t n i) (t n j))) ∧
      (∀ j, Tendsto (fun n => volume (t n j)) atTop (𝓝 (volume (s j)))) ∧
      (∀ᵐ events ∂EquilibriumExponential.sourceLaw rate,
        ∀ᶠ n in atTop, ∀ j, events (t n j) = events (s j)) := by
  obtain ⟨t, ht, hDisjT, hSum, hVol⟩ := exists_sequence s hs hFin hDisj
  refine ⟨t, ht, hDisjT, hVol, ?_⟩
  have hEach (j : Fin k) := SourceCountApproximation.ae_eventually_count_eq hr (hs j)
    (fun n => t n j) (fun n => RealIntervalRing.measurable_of_mem (ht n j)) (hSum j)
  filter_upwards [ae_all_iff.mpr hEach] with events hp
  exact eventually_all.mpr hp

end ButterflyQueues.DisjointRegionApproximation
