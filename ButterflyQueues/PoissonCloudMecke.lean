module
public import ButterflyQueues.PoissonCloud
public import ButterflyQueues.LCFSClockRestart

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.PoissonCloudMecke
variable {E : Type*} [MeasurableSpace E]

/-- Remove the selected mark by first swapping it with coordinate zero.
The other used coordinates remain present, with their labels permuted. -/
def remove (i : ℕ) (marks : ℕ → E) : ℕ → E :=
  fun k => marks (Equiv.swap 0 i (k + 1))

theorem select_preserving (μ : Measure E) [IsProbabilityMeasure μ] (i : ℕ) :
    MeasurePreserving (fun marks : ℕ → E => (marks i, remove i marks))
      (Measure.infinitePi (fun _ : ℕ => μ)) (μ.prod (Measure.infinitePi (fun _ : ℕ => μ))) := by
  have hp : MeasurePreserving (fun marks : ℕ → E => fun k => marks (Equiv.swap 0 i k))
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => μ)) := by
    refine ⟨measurable_pi_iff.mpr (fun k => measurable_pi_apply _), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) (Equiv.swap 0 i).injective
  convert (LCFSClockRestart.head_tail_preserving μ).comp hp using 1
  funext marks
  simp only [Function.comp_apply, Equiv.swap_apply_left]
  rfl

theorem lintegral_poisson (rate : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    (∫⁻ n, f n ∂poissonMeasure rate) =
      ∑' n, ENNReal.ofReal (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ)) * f n := by
  rw [poissonMeasure, lintegral_sum_measure]
  simp [lintegral_smul_measure]

theorem poisson_size_bias (rate : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * (n + 1 : ℕ) =
      ENNReal.ofReal (rate : ℝ) * ENNReal.ofReal (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem fixed_select_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E × (ℕ × (ℕ → E)) → ℝ≥0∞) (hF : Measurable F) (n i : ℕ) :
    (∫⁻ marks : ℕ → E, F (marks i, n, remove i marks) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      ∫⁻ x, ∫⁻ marks : ℕ → E, F (x, n, marks) ∂Measure.infinitePi (fun _ : ℕ => μ) ∂μ := by
  have hG : Measurable (fun pair : E × (ℕ → E) => F (pair.1, n, pair.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  rw [← lintegral_prod _ hG.aemeasurable]
  have hp := select_preserving μ i
  rw [← hp.map_eq, lintegral_map hG hp.measurable]

def selectedSum (F : E × (ℕ × (ℕ → E)) → ℝ≥0∞) (sample : ℕ × (ℕ → E)) : ℝ≥0∞ :=
  ∑ i : Fin sample.1, F (sample.2 i, sample.1 - 1, remove i sample.2)

theorem measurable_selectedSum (F : E × (ℕ × (ℕ → E)) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (selectedSum F) := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun marks : ℕ → E => ∑ i : Fin n, F (marks i, n - 1, remove i marks))
  exact Finset.measurable_sum Finset.univ (fun (i : Fin n) _ => hF.comp
    ((measurable_pi_apply i.val).prodMk (measurable_const.prodMk
      (measurable_pi_iff.mpr (fun k => measurable_pi_apply _)))))

theorem fixed_sum_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E × (ℕ × (ℕ → E)) → ℝ≥0∞) (hF : Measurable F) (n : ℕ) :
    (∫⁻ marks : ℕ → E, selectedSum F (n, marks) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      (n : ℝ≥0∞) * ∫⁻ x, ∫⁻ marks : ℕ → E, F (x, n - 1, marks) ∂Measure.infinitePi (fun _ : ℕ => μ) ∂μ := by
  have hEach (i : Fin n) : Measurable (fun marks : ℕ → E => F (marks i, n - 1, remove i marks)) :=
    hF.comp ((measurable_pi_apply i.val).prodMk (measurable_const.prodMk
      (measurable_pi_iff.mpr (fun k => measurable_pi_apply _))))
  change (∫⁻ marks : ℕ → E, ∑ i : Fin n, F (marks i, n - 1, remove i marks)
    ∂Measure.infinitePi (fun _ : ℕ => μ)) = _
  rw [lintegral_finsetSum Finset.univ (fun i _ => hEach i)]
  simp_rw [fixed_select_integral μ F hF]
  simp

/-- The full finite-cloud Mecke identity. The test function may depend
jointly on the selected mark, the remaining count, and all remaining iid
marks. No boundedness, positivity of the rate, or integrability hypothesis
is needed for this nonnegative measure identity. -/
theorem mecke (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E × (ℕ × (ℕ → E)) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, selectedSum F sample ∂PoissonCloud.law rate μ) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x, ∫⁻ sample, F (x, sample) ∂PoissonCloud.law rate μ ∂μ := by
  let I : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ∫⁻ marks : ℕ → E, F (x, n, marks)
    ∂Measure.infinitePi (fun _ : ℕ => μ) ∂μ
  let w : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ))
  have hKernel : Measurable (fun pair : E × ℕ => ∫⁻ marks : ℕ → E, F (pair.1, pair.2, marks)
      ∂Measure.infinitePi (fun _ : ℕ => μ)) :=
    (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  have hRight : (∫⁻ x, ∫⁻ sample, F (x, sample) ∂PoissonCloud.law rate μ ∂μ) = ∑' n, w n * I n := by
    have hProd (x : E) : (∫⁻ sample, F (x, sample) ∂PoissonCloud.law rate μ) =
        ∫⁻ n, ∫⁻ marks : ℕ → E, F (x, n, marks) ∂Measure.infinitePi (fun _ : ℕ => μ) ∂poissonMeasure rate := by
      exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hProd]
    rw [lintegral_lintegral_swap hKernel.aemeasurable, lintegral_poisson]
  rw [hRight, PoissonCloud.law, lintegral_prod _ (measurable_selectedSum F hF).aemeasurable]
  simp_rw [fixed_sum_integral μ F hF]
  rw [lintegral_poisson]
  change (∑' n, w n * ((n : ℝ≥0∞) * I (n - 1))) = _
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  calc
    (∑' n, w (n + 1) * (((n + 1 : ℕ) : ℝ≥0∞) * I n)) =
        ∑' n, ENNReal.ofReal (rate : ℝ) * (w n * I n) := by
      apply tsum_congr
      intro n
      rw [← mul_assoc, poisson_size_bias, mul_assoc]
    _ = _ := ENNReal.tsum_mul_left

end ButterflyQueues.PoissonCloudMecke
