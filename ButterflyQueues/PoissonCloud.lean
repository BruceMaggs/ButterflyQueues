module
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ButterflyQueues.PoissonCloud

variable {E : Type*} [MeasurableSpace E]

/-- A Poisson number of independent marks. Unused coordinates are retained
so that exploration can reveal a finite prefix without changing the law. -/
noncomputable def law (rate : ℝ≥0) (μ : Measure E) : Measure (ℕ × (ℕ → E)) :=
  (poissonMeasure rate).prod (Measure.infinitePi (fun _ : ℕ => μ))

noncomputable def product (f : E → ℝ) (sample : ℕ × (ℕ → E)) : ℝ :=
  ∏ i : Fin sample.1, f (sample.2 i)

theorem measurable_product {f : E → ℝ} (hf : Measurable f) : Measurable (product f) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun marks : ℕ → E => ∏ i : Fin n, f (marks i))
  exact Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply (i : ℕ)))

theorem fixed_product_integral (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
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

theorem poisson_power_integral (rate : ℝ≥0) (z : ℝ) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure rate) = Real.exp ((rate : ℝ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    (∑' n : ℕ, (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ)) • z ^ n) =
        Real.exp (-(rate : ℝ)) * ∑' n : ℕ, ((rate : ℝ) * z) ^ n / (n.factorial : ℝ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [smul_eq_mul, mul_pow]
      ring
    _ = Real.exp (-(rate : ℝ)) * Real.exp ((rate : ℝ) * z) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((rate : ℝ) * z)).tsum_eq, ← Real.exp_eq_exp_ℝ]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The probability generating functional of a finite Poisson point pattern.
This identifies all joint count transforms, not merely their means. -/
theorem generating_functional (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Measurable f) (hNonneg : ∀ x, 0 ≤ f x) (hBound : ∀ x, f x ≤ 1) :
    (∫ sample, product f sample ∂law rate μ) =
      Real.exp ((rate : ℝ) * ((∫ x, f x ∂μ) - 1)) := by
  have hNorm (sample : ℕ × (ℕ → E)) : ‖product f sample‖ ≤ 1 := by
    unfold product
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun _ _ => hNonneg _))]
    exact Finset.prod_le_one₀ (fun _ _ => hNonneg _) (fun _ _ => hBound _)
  have : IsProbabilityMeasure (law rate μ) := by unfold law; infer_instance
  have hInt : Integrable (product f) (law rate μ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_product hf).aestronglyMeasurable
      (Filter.Eventually.of_forall hNorm)
  rw [law, integral_prod _ hInt]
  simp_rw [product, fixed_product_integral μ hf]
  exact poisson_power_integral rate _

/-- Laplace functional for an arbitrary nonnegative measurable mark cost. -/
theorem laplace_functional (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    {h : E → ℝ} (hh : Measurable h) (hNonneg : ∀ x, 0 ≤ h x) :
    (∫ sample : ℕ × (ℕ → E), Real.exp (-(∑ i : Fin sample.1, h (sample.2 i))) ∂law rate μ) =
      Real.exp (-(rate : ℝ) * ∫ x, (1 - Real.exp (-h x)) ∂μ) := by
  have hf : Measurable (fun x => Real.exp (-h x)) := hh.neg.exp
  have hLe (x : E) : Real.exp (-h x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hNonneg x))
  have hInt : Integrable (fun x => Real.exp (-h x)) μ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hLe x))
  have hResult := generating_functional rate μ hf (fun x => (Real.exp_pos _).le) hLe
  have hProduct (sample : ℕ × (ℕ → E)) :
      product (fun x => Real.exp (-h x)) sample = Real.exp (-(∑ i : Fin sample.1, h (sample.2 i))) := by
    simp only [product, ← Real.exp_sum, Finset.sum_neg_distrib]
  simp_rw [hProduct] at hResult
  rw [integral_sub (integrable_const (1 : ℝ)) hInt, integral_const, probReal_univ, one_smul]
  convert hResult using 1
  congr 1
  ring

noncomputable def count (s : Set E) (sample : ℕ × (ℕ → E)) : ℕ := by
  classical
  exact ∑ i : Fin sample.1, if sample.2 i ∈ s then 1 else 0

theorem count_generating_function (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    {s : Set E} (hs : MeasurableSet s) {z : ℝ} (hz : 0 ≤ z) (hzOne : z ≤ 1) :
    (∫ sample, z ^ count s sample ∂law rate μ) =
      Real.exp ((rate : ℝ) * μ.real s * (z - 1)) := by
  classical
  let f : E → ℝ := fun x => if x ∈ s then z else 1
  have hf : Measurable f := Measurable.ite hs measurable_const measurable_const
  have hNonneg (x : E) : 0 ≤ f x := by dsimp [f]; split_ifs <;> positivity
  have hBound (x : E) : f x ≤ 1 := by dsimp [f]; split_ifs <;> simp_all
  have hProduct (sample : ℕ × (ℕ → E)) : product f sample = z ^ count s sample := by
    unfold product count
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [f]
    split_ifs <;> simp
  have hIndicator : Integrable (s.indicator (fun _ : E => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hF : f = fun x => 1 + (z - 1) * s.indicator (fun _ : E => (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ s <;> simp [f, hx]
  have hIntegral : (∫ x, f x ∂μ) = 1 + (z - 1) * μ.real s := by
    have hI : (∫ x, s.indicator (fun _ : E => (1 : ℝ)) x ∂μ) = μ.real s := by
      exact integral_indicator_one hs
    rw [hF, integral_add (integrable_const (1 : ℝ)) (hIndicator.const_mul _),
      integral_const_mul, hI, integral_const, probReal_univ, one_smul]
  have hResult := generating_functional rate μ hf hNonneg hBound
  simp_rw [hProduct, hIntegral] at hResult
  convert hResult using 1
  congr 1
  ring

end ButterflyQueues.PoissonCloud
