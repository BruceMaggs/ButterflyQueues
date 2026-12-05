module
public import ButterflyQueues.PoissonPatternNormalize

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonPatternScale
open PoissonPattern PoissonPatternNormalize
variable {E : Type*} [MeasurableSpace E] [Inhabited E]

theorem real_smul_mass (c : ℝ≥0) (μ : Measure E) :
    ((c : ℝ≥0∞) • μ).real Set.univ = (c : ℝ) * μ.real Set.univ := by
  simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

theorem weight_smul (rate c : ℝ≥0) (μ : Measure E) (n : ℕ) :
    weight rate ((c : ℝ≥0∞) • μ) n * (c : ℝ≥0∞) ^ n = weight (rate * c) μ n := by
  unfold weight
  rw [real_smul_mass]
  have hc : ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hPow : ENNReal.ofReal ((c : ℝ) ^ n) = (c : ℝ≥0∞) ^ n := by
    exact (ENNReal.ofReal_pow c.property n).trans (congrArg (fun x : ℝ≥0∞ => x ^ n) hc)
  rw [← hPow, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [NNReal.coe_mul, mul_pow]
  have hExp : Real.exp (-(rate : ℝ) * ((c : ℝ) * μ.real Set.univ)) =
      Real.exp (-((rate : ℝ) * (c : ℝ)) * μ.real Set.univ) := by congr 1; ring
  rw [hExp]
  ring

/-- Moving a finite scalar between the mark measure and the rate leaves
the full finite-pattern distribution unchanged. -/
theorem law_smul (rate c : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] :
    law rate ((c : ℝ≥0∞) • μ) = law (rate * c) μ := by
  unfold law
  apply congrArg Measure.sum
  funext n
  rw [fixedLaw_smul μ (c : ℝ≥0∞) (by simp) n, smul_smul, weight_smul]

end ButterflyQueues.PoissonPatternScale
