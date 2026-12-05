module
public import ButterflyQueues.PoissonCloud
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonCloudComplex
variable {E : Type*} [MeasurableSpace E]

def product (f : E → ℂ) (sample : ℕ × (ℕ → E)) : ℂ := ∏ i : Fin sample.1, f (sample.2 i)

theorem measurable_product {f : E → ℂ} (hf : Measurable f) : Measurable (product f) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun marks : ℕ → E => ∏ i : Fin n, f (marks i))
  exact Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply (i : ℕ)))

theorem fixed_product_integral (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℂ} (hf : Measurable f) (n : ℕ) :
    (∫ marks : ℕ → E, ∏ i : Fin n, f (marks i) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      (∫ x, f x ∂μ) ^ n := by
  have hInd : iIndepFun (fun i : Fin n => fun marks : ℕ → E => marks i)
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
    (iIndepFun_infinitePi (fun _ : ℕ => (measurable_id : Measurable (id : E → E)))).precomp Fin.val_injective
  rw [hInd.integral_fun_prod_comp (fun _ => (measurable_pi_apply _).aemeasurable)
    (fun _ => hf.aestronglyMeasurable)]
  have hEval (i : Fin n) :
      (∫ marks : ℕ → E, f (marks i) ∂Measure.infinitePi (fun _ : ℕ => μ)) = ∫ x, f x ∂μ := by
    have hMap := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (i : ℕ)).map_eq
    calc
      _ = ∫ x, f x ∂(Measure.infinitePi (fun _ : ℕ => μ)).map (Function.eval (i : ℕ)) :=
        (integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  simp_rw [hEval]
  simp

theorem poisson_power_integral (rate : ℝ≥0) (z : ℂ) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure rate) = Complex.exp ((rate : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = (Real.exp (-(rate : ℝ)) : ℂ) * ∑' n : ℕ, ((rate : ℂ) * z) ^ n / (n.factorial : ℂ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
      ring
    _ = (Real.exp (-(rate : ℝ)) : ℂ) * Complex.exp ((rate : ℂ) * z) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((rate : ℂ) * z)).tsum_eq, Complex.exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- The complex generating functional identifies joint colour-count laws,
including independence, by characteristic functions. -/
theorem generating_functional (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℂ} (hf : Measurable f) (hBound : ∀ x, ‖f x‖ ≤ 1) :
    (∫ sample, product f sample ∂PoissonCloud.law rate μ) =
      Complex.exp ((rate : ℂ) * ((∫ x, f x ∂μ) - 1)) := by
  have hNorm (sample : ℕ × (ℕ → E)) : ‖product f sample‖ ≤ 1 := by
    unfold product
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hBound _)
  have : IsProbabilityMeasure (PoissonCloud.law rate μ) := by unfold PoissonCloud.law; infer_instance
  have hInt : Integrable (product f) (PoissonCloud.law rate μ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_product hf).aestronglyMeasurable
      (Filter.Eventually.of_forall hNorm)
  rw [PoissonCloud.law, integral_prod _ hInt]
  simp_rw [product, fixed_product_integral μ hf]
  exact poisson_power_integral rate _
end ButterflyQueues.PoissonCloudComplex
