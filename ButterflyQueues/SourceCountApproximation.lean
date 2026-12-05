module
public import ButterflyQueues.FiniteRealGrid
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal symmDiff Topology
noncomputable section

namespace ButterflyQueues.SourceCountApproximation

/-- Every measurable source count is either zero or at least one. This
uses the concrete sum of unit point masses, not an assumed Poisson law. -/
theorem ae_zero_or_one_le {rate : ℝ≥0} (hr : 0 < rate) {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, events s = 0 ∨ 1 ≤ events s := by
  apply EquilibriumExponential.ae_source_of_gap_property hr
    (fun events => events s = 0 ∨ 1 ≤ events s)
    ((measurableSet_eq_fun (Measure.measurable_coe hs) measurable_const).union
      (measurableSet_le measurable_const (Measure.measurable_coe hs)))
  apply Eventually.of_forall
  intro gaps phase
  classical
  by_cases hHit : ∃ i, BilateralRenewal.anchor gaps i - phase ∈ s
  · right
    obtain ⟨i, hi⟩ := hHit
    rw [BilateralRenewal.state, Measure.sum_apply _ hs]
    calc
      (1 : ℝ≥0∞) = Measure.dirac (BilateralRenewal.anchor gaps i - phase) s := by
        simp [Measure.dirac_apply' _ hs, hi]
      _ ≤ ∑' j : ℤ, Measure.dirac (BilateralRenewal.anchor gaps j - phase) s := by
        exact le_tsum (fun j : ℤ => Measure.dirac (BilateralRenewal.anchor gaps j - phase) s) i
  · left
    rw [BilateralRenewal.state, Measure.sum_apply _ hs]
    apply tsum_eq_zero_iff.mpr
    intro i
    have hi : BilateralRenewal.anchor gaps i - phase ∉ s := fun hi => hHit ⟨i, hi⟩
    simp [Measure.dirac_apply' _ hs, hi]

/-- The probability that two measurable regions have different counts is
at most their symmetric-difference intensity. -/
theorem mismatch_probability_le {rate : ℝ≥0} (hr : 0 < rate) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    EquilibriumExponential.sourceLaw rate {events | events s ≠ events t} ≤
      (rate : ℝ≥0∞) * volume (s ∆ t) := by
  have hAE := ae_zero_or_one_le hr (hs.symmDiff ht)
  have hSub : {events : Measure ℝ | events s ≠ events t} ≤ᵐ[EquilibriumExponential.sourceLaw rate]
      {events | 1 ≤ events (s ∆ t)} := by
    filter_upwards [hAE] with events hp
    intro hNe
    rcases hp with hZero | hOne
    · exact False.elim (hNe (measure_congr (measure_symmDiff_eq_zero_iff.mp hZero)))
    · exact hOne
  apply (measure_mono_ae hSub).trans
  simpa only [div_one] using SourceIntensity.count_tail_le hr (s ∆ t) (hs.symmDiff ht)
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ENNReal.one_ne_top

/-- Summable symmetric-difference errors imply almost-sure eventual
EXACT equality of counts, even for unbounded measurable regions. -/
theorem ae_eventually_count_eq {rate : ℝ≥0} (hr : 0 < rate) {s : Set ℝ} (hs : MeasurableSet s)
    (t : ℕ → Set ℝ) (ht : ∀ n, MeasurableSet (t n))
    (hSum : (∑' n, volume (t n ∆ s)) ≠ ⊤) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate,
      ∀ᶠ n in atTop, events (t n) = events s := by
  have hBound : (∑' n, EquilibriumExponential.sourceLaw rate
      {events | events (t n) ≠ events s}) ≤ (rate : ℝ≥0∞) * ∑' n, volume (t n ∆ s) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (fun n => mismatch_probability_le hr (ht n) hs)
  have hFinite := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hSum) hBound
  simpa only [mem_ofPred_eq, not_not] using ae_eventually_notMem hFinite

end ButterflyQueues.SourceCountApproximation
