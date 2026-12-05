module
public import ButterflyQueues.SourcePoissonIntervals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal symmDiff
noncomputable section

namespace ButterflyQueues.SourceIntensity

/-- The expected counting measure of the actual stationary source. -/
def intensity (rate : ℝ≥0) : Measure ℝ := (EquilibriumExponential.sourceLaw rate).bind id

theorem intensity_apply (rate : ℝ≥0) (s : Set ℝ) (hs : MeasurableSet s) :
    intensity rate s = ∫⁻ events : Measure ℝ, events s ∂EquilibriumExponential.sourceLaw rate :=
  Measure.bind_apply hs measurable_id.aemeasurable

theorem intensity_Ioc {rate : ℝ≥0} (hr : 0 < rate) (a b : ℝ) (hab : a ≤ b) :
    intensity rate (Set.Ioc a b) = (rate : ℝ≥0∞) * volume (Set.Ioc a b) := by
  have hEnd : a + (Real.toNNReal (b - a) : ℝ) = b := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    ring
  have hMean := SourcePoissonIntervals.interval_count_mean hr a (Real.toNNReal (b - a))
  rw [hEnd] at hMean
  rw [intensity_apply rate _ measurableSet_Ioc]
  simpa only [Real.volume_Ioc, ENNReal.ofReal] using hMean

/-- Exact intensity on all Borel sets, derived from the proved Poisson
interval counts and measure uniqueness rather than assumed as a rate axiom. -/
theorem intensity_eq {rate : ℝ≥0} (hr : 0 < rate) :
    intensity rate = (rate : ℝ≥0∞) • (volume : Measure ℝ) := by
  have hIntervals {a b : ℝ} (hab : a < b) :
      intensity rate (Set.Ioc a b) = ((rate : ℝ≥0∞) • (volume : Measure ℝ)) (Set.Ioc a b) := by
    rw [intensity_Ioc hr a b hab.le, smul_apply, smul_eq_mul]
  apply Measure.ext_of_Ioc' _ _ (fun a b hab => ?_) (fun a b hab => hIntervals hab)
  rw [hIntervals hab, smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- Expected counts for arbitrary measurable sets, including unbounded
sets. This gives finite expected counts whenever their volume is finite. -/
theorem expected_count {rate : ℝ≥0} (hr : 0 < rate) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ events : Measure ℝ, events s ∂EquilibriumExponential.sourceLaw rate) =
      (rate : ℝ≥0∞) * volume s := by
  rw [← intensity_apply rate s hs, intensity_eq hr, smul_apply, smul_eq_mul]


/-- Finite-volume Borel regions contain finitely many arrivals almost surely. -/
theorem ae_count_finite {rate : ℝ≥0} (hr : 0 < rate) (s : Set ℝ)
    (hs : MeasurableSet s) (hFin : volume s ≠ ⊤) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, events s < ⊤ := by
  apply ae_lt_top (Measure.measurable_coe hs)
  rw [expected_count hr s hs]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hFin

/-- Lebesgue-null arrival regions contain no source points almost surely. -/
theorem ae_count_zero {rate : ℝ≥0} (hr : 0 < rate) (s : Set ℝ)
    (hs : MeasurableSet s) (hNull : volume s = 0) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, events s = 0 := by
  apply (lintegral_eq_zero_iff (Measure.measurable_coe hs)).mp
  rw [expected_count hr s hs, hNull, mul_zero]

/-- Changing a region by a Lebesgue-null set does not change its source count. -/
theorem ae_count_congr {rate : ℝ≥0} (hr : 0 < rate) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hEq : s =ᵐ[volume] t) :
    (fun events : Measure ℝ => events s) =ᵐ[EquilibriumExponential.sourceLaw rate]
      (fun events => events t) := by
  have hZero := ae_count_zero hr (s ∆ t) (hs.symmDiff ht)
    (measure_symmDiff_eq_zero_iff.mpr hEq)
  filter_upwards [hZero] with events hp
  exact measure_congr (measure_symmDiff_eq_zero_iff.mp hp)

/-- A quantitative bound for the probability of a large count in any
measurable error region, used when approximating arrival sets. -/
theorem count_tail_le {rate : ℝ≥0} (hr : 0 < rate) (s : Set ℝ)
    (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hεFin : ε ≠ ⊤) :
    EquilibriumExponential.sourceLaw rate {events | ε ≤ events s} ≤
      ((rate : ℝ≥0∞) * volume s) / ε := by
  have h := meas_ge_le_lintegral_div (μ := EquilibriumExponential.sourceLaw rate)
    (Measure.measurable_coe hs).aemeasurable hε hεFin
  rwa [expected_count hr s hs] at h
end ButterflyQueues.SourceIntensity
