module
public import ButterflyQueues.LCFSPopulationMean
public import ButterflyQueues.RealRationalCounts
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.OrderedPointRecovery

def points (epoch : ℤ → ℝ) : Measure ℝ := Measure.sum (fun i => Measure.dirac (epoch i))

theorem atom_nonzero_iff (epoch : ℤ → ℝ) (x : ℝ) :
    points epoch {x} ≠ 0 ↔ x ∈ Set.range epoch := by
  classical
  rw [points, Measure.sum_apply _ (measurableSet_singleton x)]
  have hz : (∑' i : ℤ, (Measure.dirac (epoch i)) {x}) = 0 ↔
      ∀ i, (Measure.dirac (epoch i)) {x} = 0 := ENNReal.tsum_eq_zero
  rw [ne_eq, hz]
  simp only [not_forall, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_contra hn
    exact hi (by simp [Measure.dirac_apply', hn])
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp⟩

theorem range_eq_of_points_eq {left right : ℤ → ℝ}
    (h : points left = points right) : Set.range left = Set.range right := by
  ext x
  rw [← atom_nonzero_iff, ← atom_nonzero_iff, h]

def matching {left right : ℤ → ℝ} (h : Set.range left = Set.range right) (i : ℤ) : ℤ :=
  Classical.choose (show ∃ j, right j = left i from (show left i ∈ Set.range right from h ▸ Set.mem_range_self i))

theorem matching_eq {left right : ℤ → ℝ} (h : Set.range left = Set.range right) (i : ℤ) :
    right (matching h i) = left i := by
  unfold matching
  exact Classical.choose_spec (show ∃ j, right j = left i from
    (show left i ∈ Set.range right from h ▸ Set.mem_range_self i))

theorem matching_strictMono {left right : ℤ → ℝ} (h : Set.range left = Set.range right)
    (hl : StrictMono left) (hr : StrictMono right) : StrictMono (matching h) := by
  intro i j hij
  apply hr.lt_iff_lt.mp
  rw [matching_eq h i, matching_eq h j]
  exact hl hij

theorem matching_surjective {left right : ℤ → ℝ} (h : Set.range left = Set.range right)
    (hr : StrictMono right) : Function.Surjective (matching h) := by
  intro j
  obtain ⟨i, hi⟩ := (show right j ∈ Set.range left from h.symm ▸ Set.mem_range_self j)
  exact ⟨i, hr.injective ((matching_eq h i).trans hi)⟩

theorem matching_succ {left right : ℤ → ℝ} (h : Set.range left = Set.range right)
    (hl : StrictMono left) (hr : StrictMono right) (i : ℤ) :
    matching h (i + 1) = matching h i + 1 := by
  have hm := matching_strictMono h hl hr
  have hs := hm (show i < i + 1 by omega)
  obtain ⟨j, hj⟩ := matching_surjective h hr (matching h i + 1)
  have hij : i < j := hm.lt_iff_lt.mp (by rw [hj]; omega)
  have hji : j ≤ i + 1 := hm.le_iff_le.mp (by rw [hj]; omega)
  have : j = i + 1 := by omega
  simpa only [this] using hj

/-- A simple, ordered, bi-infinite point process has a unique indexing
once index zero is the last strictly negative event and index one is
the first nonnegative event. -/
theorem indexed_eq {left right : ℤ → ℝ} (hl : StrictMono left) (hr : StrictMono right)
    (hl0 : left 0 < 0) (hl1 : 0 ≤ left 1)
    (hr0 : right 0 < 0) (hr1 : 0 ≤ right 1)
    (hPoints : points left = points right) : left = right := by
  have h := range_eq_of_points_eq hPoints
  have hm := matching_strictMono h hl hr
  have hz : matching h 0 ≤ 0 := by
    by_contra hn
    have hb := hr.monotone (show 1 ≤ matching h 0 by omega)
    rw [matching_eq h _] at hb
    linarith
  have ho : 1 ≤ matching h 1 := by
    by_contra hn
    have hb := hr.monotone (show matching h 1 ≤ 0 by omega)
    rw [matching_eq h _] at hb
    linarith
  have hs := matching_succ h hl hr 0
  have hf0 : matching h 0 = 0 := by simp only [zero_add] at hs; omega
  have hf : ∀ i, matching h i = i := by
    intro i
    induction i using Int.induction_on with
    | zero => exact hf0
    | succ n ih => rw [matching_succ h hl hr, ih]
    | pred n ih =>
      have he := matching_succ h hl hr (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega, ih] at he
      omega
  funext i
  simpa only [hf i] using (matching_eq h i).symm

open BilateralRenewal

theorem gaps_phase_eq {left right : Gaps × ℝ}
    (hl : ∀ i, 0 < (left.1 i : ℝ)) (hr : ∀ i, 0 < (right.1 i : ℝ))
    (hlPhase : 0 < left.2 ∧ left.2 ≤ roof left.1)
    (hrPhase : 0 < right.2 ∧ right.2 ≤ roof right.1)
    (hState : state left = state right) : left = right := by
  have hlMono : StrictMono (fun i : ℤ => anchor left.1 i - left.2) := by
    apply strictMono_int_of_lt_succ
    intro i
    rw [anchor_succ]
    linarith [hl i]
  have hrMono : StrictMono (fun i : ℤ => anchor right.1 i - right.2) := by
    apply strictMono_int_of_lt_succ
    intro i
    rw [anchor_succ]
    linarith [hr i]
  have hOne (gaps : Gaps) : anchor gaps 1 = roof gaps := by
    simpa only [zero_add, anchor_zero, zero_add, roof] using anchor_succ gaps 0
  have hEpoch := indexed_eq hlMono hrMono (by simp only [anchor_zero]; linarith)
    (by rw [hOne]; linarith [hlPhase.2]) (by simp only [anchor_zero]; linarith)
    (by rw [hOne]; linarith [hrPhase.2]) hState
  have hPhase : left.2 = right.2 := by
    have h := congrFun hEpoch 0
    simp only [anchor_zero, zero_sub] at h
    linarith
  apply Prod.ext
  · funext i
    apply NNReal.coe_injective
    have ha := congrFun hEpoch i
    have hb := congrFun hEpoch (i + 1)
    rw [anchor_succ, anchor_succ] at hb
    linarith
  · exact hPhase

/-- Rational bounded-window counts determine any locally finite measure,
including an infinite two-sided Poisson arrival measure. -/
theorem eq_of_locallyFinite_encode_eq (μ ν : Measure ℝ)
    (hLocal : EquilibriumExponential.LocallyFinite μ)
    (h : RealRationalCounts.encode μ = RealRationalCounts.encode ν) : μ = ν := by
  apply Measure.ext_of_generateFrom_of_cover_subset RealRationalCounts.generates
    RealRationalCounts.piSystem (T := range RealIntervalRing.window) ?_
      (countable_range _) ?_ ?_ ?_
  · rintro _ ⟨n, rfl⟩
    refine ⟨(-(n : ℚ), n), ?_⟩
    simp [RealIntervalRing.window]
  · rw [sUnion_range, RealIntervalRing.windows_cover]
  · rintro s ⟨n, rfl⟩
    exact ne_top_of_le_ne_top (hLocal n) (measure_mono Set.Ioc_subset_Icc_self)
  · rintro _ ⟨ab, rfl⟩
    exact congrFun h ab
end ButterflyQueues.OrderedPointRecovery
