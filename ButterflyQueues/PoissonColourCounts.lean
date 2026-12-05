module
public import ButterflyQueues.PoissonCloudComplex
public import ButterflyQueues.PoissonInput
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonColourCounts
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def counts (sample : ℕ × (ℕ → ι)) (j : ι) : ℝ := by
  classical
  exact ∑ i : Fin sample.1, if sample.2 i = j then 1 else 0

theorem measurable_counts : Measurable (counts (ι := ι)) := by
  classical
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun marks : ℕ → ι => ∑ i : Fin n, if marks i = j then (1 : ℝ) else 0)
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite
    ((measurableSet_singleton j).preimage (measurable_pi_apply (i : ℕ))) measurable_const measurable_const)

def phase (t : ι → ℝ) (j : ι) : ℂ := Complex.exp ((t j : ℂ) * Complex.I)

theorem phase_norm (t : ι → ℝ) (j : ι) : ‖phase t j‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem weighted_counts (sample : ℕ × (ℕ → ι)) (t : ι → ℝ) :
    (∑ j, counts sample j * t j) = ∑ i : Fin sample.1, t (sample.2 i) := by
  classical
  simp only [counts, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem phase_product (sample : ℕ × (ℕ → ι)) (t : ι → ℝ) :
    Complex.exp (((∑ j, counts sample j * t j : ℝ) : ℂ) * Complex.I) =
      PoissonCloudComplex.product (phase t) sample := by
  rw [weighted_counts]
  simp only [PoissonCloudComplex.product, phase, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum]

theorem mass_sum (μ : Measure ι) [IsProbabilityMeasure μ] :
    ∑ j, μ.real {j} = 1 := by
  have h := integral_fintype (μ := μ) (integrable_const (1 : ℝ))
  simpa using h.symm

theorem integral_phase (μ : Measure ι) [IsProbabilityMeasure μ] (t : ι → ℝ) :
    (∫ j, phase t j ∂μ) = ∑ j, (μ.real {j} : ℂ) * phase t j := by
  have hi : Integrable (phase t) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable (phase t)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun j => (phase_norm t j).le))
  simpa only [Complex.real_smul] using integral_fintype hi

theorem count_charFun (rate : ℝ≥0) (μ : Measure ι) [IsProbabilityMeasure μ]
    (t : EuclideanSpace ℝ ι) :
    charFun (((PoissonCloud.law rate μ).map counts).map (WithLp.toLp 2)) t =
      Complex.exp ((rate : ℂ) * ((∫ j, phase (fun j => t j) j ∂μ) - 1)) := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map measurable_counts.aemeasurable (by fun_prop)]
  simp only [PiLp.inner_apply, Real.inner_apply, PiLp.toLp_apply]
  have hEq : (fun sample : ℕ × (ℕ → ι) =>
      Complex.exp (((∑ j, counts sample j * t j : ℝ) : ℂ) * Complex.I)) =
      PoissonCloudComplex.product (phase (fun j => t j)) := by
    funext sample
    exact phase_product sample _
  rw [hEq]
  exact PoissonCloudComplex.generating_functional rate μ (measurable_of_countable _)
    (fun j => (phase_norm _ j).le)

def colourRate (rate : ℝ≥0) (μ : Measure ι) (j : ι) : ℝ≥0 := rate * (μ {j}).toNNReal

theorem colourRate_coe (rate : ℝ≥0) (μ : Measure ι) (j : ι) :
    (colourRate rate μ j : ℝ) = (rate : ℝ) * μ.real {j} := by
  simp [colourRate, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

theorem count_charFun_factor (rate : ℝ≥0) (μ : Measure ι) [IsProbabilityMeasure μ]
    (t : EuclideanSpace ℝ ι) :
    charFun (((PoissonCloud.law rate μ).map counts).map (WithLp.toLp 2)) t =
      ∏ j, charFun ((poissonMeasure (colourRate rate μ j)).map (fun n : ℕ => (n : ℝ))) (t j) := by
  rw [count_charFun]
  simp_rw [charFun_map_cast_poissonMeasure]
  rw [← Complex.exp_sum]
  congr 1
  have hMass : (∑ j, (μ.real {j} : ℂ)) = 1 := by exact_mod_cast mass_sum μ
  have hRate (j : ι) : (colourRate rate μ j : ℂ) = (rate : ℂ) * (μ.real {j} : ℂ) := by
    exact_mod_cast colourRate_coe rate μ j
  simp_rw [hRate]
  rw [integral_phase]
  calc
    _ = (rate : ℂ) * ∑ j, (μ.real {j} : ℂ) * (phase (fun j => t j) j - 1) := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hMass]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold phase
      ring

/-- A Poisson number of iid categorical marks splits into independent
Poisson counts, with rates given by the mark probabilities. Zero-probability
colours are included, with no positivity assumption on any colour rate. -/
theorem joint_law (rate : ℝ≥0) (μ : Measure ι) [IsProbabilityMeasure μ] :
    (PoissonCloud.law rate μ).map counts =
      Measure.pi (fun j => (poissonMeasure (colourRate rate μ j)).map (fun n : ℕ => (n : ℝ))) := by
  have : IsProbabilityMeasure (PoissonCloud.law rate μ) := by unfold PoissonCloud.law; infer_instance
  have : IsProbabilityMeasure ((PoissonCloud.law rate μ).map counts) :=
    (Measure.isProbabilityMeasure_map_iff measurable_counts.aemeasurable).2 inferInstance
  exact charFun_eq_pi_iff.mp (count_charFun_factor rate μ)

theorem count_law (rate : ℝ≥0) (μ : Measure ι) [IsProbabilityMeasure μ] (j : ι) :
    (PoissonCloud.law rate μ).map (fun sample => counts sample j) =
      (poissonMeasure (colourRate rate μ j)).map (fun n : ℕ => (n : ℝ)) := by
  have hEval := (measurePreserving_eval
    (μ := fun j => (poissonMeasure (colourRate rate μ j)).map (fun n : ℕ => (n : ℝ))) j).map_eq
  calc
    _ = ((PoissonCloud.law rate μ).map counts).map (Function.eval j) :=
      (Measure.map_map (measurable_pi_apply j) measurable_counts).symm
    _ = _ := by rw [joint_law]; exact hEval

theorem counts_independent (rate : ℝ≥0) (μ : Measure ι) [IsProbabilityMeasure μ] :
    iIndepFun (fun j sample => counts sample j) (PoissonCloud.law rate μ) := by
  have : IsProbabilityMeasure (PoissonCloud.law rate μ) := by unfold PoissonCloud.law; infer_instance
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j =>
    ((measurable_pi_apply j).comp measurable_counts).aemeasurable)).mpr
  change (PoissonCloud.law rate μ).map counts =
    Measure.pi (fun j => (PoissonCloud.law rate μ).map (fun sample => counts sample j))
  simp_rw [count_law]
  exact joint_law rate μ

/-- The two queue rates are exactly the prescribed routing rates, also
when p is zero or one. -/
theorem routing_rate (rate : ℝ≥0) (p : unitInterval) (port : Bool) :
    (colourRate rate (bernoulliMeasure true false p) port : ℝ) =
      (rate : ℝ) * QueueInput.portProbability p port := by
  rw [colourRate_coe]
  cases port <;> simp [bernoulliMeasure_real_apply p (measurableSet_singleton _), QueueInput.portProbability]

theorem routing_counts_independent (rate : ℝ≥0) (p : unitInterval) :
    iIndepFun (fun port sample => counts sample port)
      (PoissonCloud.law rate (bernoulliMeasure true false p)) :=
  counts_independent rate (bernoulliMeasure true false p)
end ButterflyQueues.PoissonColourCounts
