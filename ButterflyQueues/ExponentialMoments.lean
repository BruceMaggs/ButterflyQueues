module
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false
@[expose] public section
open MeasureTheory ProbabilityTheory Real

namespace ButterflyQueues.QueueInput

theorem expMeasure_ae_pos {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂expMeasure r, 0 < x := by
  have := isProbabilityMeasure_expMeasure hr
  have hZero : (expMeasure r).real (Set.Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq hr]
    norm_num
  rw [ae_iff]
  change expMeasure r {x | ¬0 < x} = 0
  have hMeasure : expMeasure r (Set.Iic 0) = 0 :=
    (measureReal_eq_zero_iff (μ := expMeasure r) (s := Set.Iic 0)).mp hZero
  have hSet : {x : ℝ | ¬0 < x} = Set.Iic 0 := by ext x; simp
  rw [hSet]
  exact hMeasure

theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) volume := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := gammaPDF a r)
    ((measurable_gammaPDFReal a r).ennreal_ofReal.aemeasurable)
    (by rw [lintegral_gammaPDF_eq_one ha hr]; exact ENNReal.one_ne_top)
  simpa only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)] using h

theorem integral_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have h := integral_toReal (μ := volume) (f := gammaPDF a r)
    ((measurable_gammaPDFReal a r).ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))
  rw [lintegral_gammaPDF_eq_one ha hr] at h
  simpa only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _),
    ENNReal.toReal_one] using h

theorem exponential_first_moment_density {r : ℝ} (hr : 0 < r) (x : ℝ) :
    exponentialPDFReal r x * x = r⁻¹ * gammaPDFReal 2 r x := by
  have hGamma : Gamma 2 = 1 := by
    convert Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  simp only [exponentialPDFReal, gammaPDFReal]
  split_ifs with hx
  · simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one,
      hGamma, show (2 : ℝ) - 1 = 1 by norm_num, rpow_two]
    field_simp
  · simp

theorem integrable_expMeasure_id {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) := by
  change Integrable (fun x : ℝ => x) (volume.withDensity (exponentialPDF r))
  rw [integrable_withDensity_iff_integrable_smul' (f := exponentialPDF r)
    ((measurable_exponentialPDFReal r).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [smul_eq_mul, exponentialPDF,
    ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr _),
    exponential_first_moment_density hr] using
    (integrable_gammaPDFReal (a := 2) (by norm_num) hr).const_mul r⁻¹

theorem integral_expMeasure_id {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, x ∂expMeasure r = r⁻¹ := by
  change (∫ x : ℝ, x ∂volume.withDensity (exponentialPDF r)) = r⁻¹
  rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF r)
    ((measurable_exponentialPDFReal r).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, exponentialPDF,
    ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr _),
    exponential_first_moment_density hr, integral_const_mul,
    integral_gammaPDFReal (a := 2) (by norm_num) hr, mul_one]

end ButterflyQueues.QueueInput
