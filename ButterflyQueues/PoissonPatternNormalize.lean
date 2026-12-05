module
public import ButterflyQueues.PoissonPattern

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonPatternNormalize
open PoissonPattern
variable {E : Type*} [MeasurableSpace E] [Inhabited E]

theorem pi_const_smul (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ≥0∞) (hc : c ≠ ⊤) (n : ℕ) :
    Measure.pi (fun _ : Fin n => c • μ) = c ^ n • Measure.pi (fun _ : Fin n => μ) := by
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top μ Set.univ)⟩
  apply Measure.pi_eq
  intro s hs
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem fixedLaw_smul (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ≥0∞) (hc : c ≠ ⊤) (n : ℕ) :
    fixedLaw (c • μ) n = c ^ n • fixedLaw μ n := by
  unfold fixedLaw
  rw [pi_const_smul μ c hc, Measure.map_smul _ (measurable_vectorList n).aemeasurable]

def mass (μ : Measure E) : ℝ≥0 := ⟨μ.real Set.univ, measureReal_nonneg⟩

theorem mass_coe (μ : Measure E) [IsFiniteMeasure μ] : (mass μ : ℝ≥0∞) = μ Set.univ := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)

theorem reconstruct (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    μ = (mass μ : ℝ≥0∞) • ProbabilityTheory.cond μ Set.univ := by
  rw [mass_coe, ProbabilityTheory.cond, Measure.restrict_univ, smul_smul,
    ENNReal.mul_inv_cancel hμ (measure_ne_top μ Set.univ), one_smul]

theorem normalized_weight (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    weight rate μ n * (mass μ : ℝ≥0∞) ^ n = weight (rate * mass μ) ν n := by
  unfold weight
  have hMass : ENNReal.ofReal (mass μ : ℝ) = (mass μ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  rw [show ν.real Set.univ = 1 from probReal_univ, mul_one, ← hMass,
    ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ mass μ from (mass μ).property),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change (Real.exp (-(rate : ℝ) * μ.real Set.univ) * (rate : ℝ) ^ n / (n.factorial : ℝ)) *
      (μ.real Set.univ) ^ n =
    Real.exp (-((rate : ℝ) * μ.real Set.univ)) * ((rate : ℝ) * μ.real Set.univ) ^ n / (n.factorial : ℝ)
  rw [mul_pow]
  ring

/-- Normalize a finite nonzero mark measure. The point count becomes
Poisson with rate times total mark mass, and conditional on that count
all marks have the normalized original mark measure. -/
theorem law_normalize (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    law rate μ = law (rate * mass μ) (ProbabilityTheory.cond μ Set.univ) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) (s := Set.univ) hμ
  unfold law
  apply congrArg Measure.sum
  funext n
  have hFixed : fixedLaw μ n = (mass μ : ℝ≥0∞) ^ n • fixedLaw (ProbabilityTheory.cond μ Set.univ) n := by
    conv_lhs => rw [reconstruct μ hμ]
    exact fixedLaw_smul _ _ (by simp) n
  rw [hFixed, smul_smul, normalized_weight rate μ (ProbabilityTheory.cond μ Set.univ) n]

theorem law_probability (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    IsProbabilityMeasure (law rate μ) := by
  rw [law_normalize rate μ hμ]
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) (s := Set.univ) hμ
  rw [← encoded_cloud_law]
  have : IsProbabilityMeasure (PoissonCloud.law (rate * mass μ) (ProbabilityTheory.cond μ Set.univ)) := by
    unfold PoissonCloud.law; infer_instance
  infer_instance

theorem law_as_cloud (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    law rate μ = (PoissonCloud.law (rate * mass μ) (ProbabilityTheory.cond μ Set.univ)).map encode := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) (s := Set.univ) hμ
  rw [law_normalize rate μ hμ, encoded_cloud_law]

theorem count_law (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ Set.univ ≠ 0) :
    (law rate μ).map List.length = poissonMeasure (rate * mass μ) := by
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) (s := Set.univ) hμ
  rw [law_as_cloud rate μ hμ,
    Measure.map_map FiniteListSpace.measurable_length measurable_encode]
  have hLength : (List.length : List E → ℕ) ∘ encode = Prod.fst := by
    funext sample
    simp [encode, takeMarks, vectorList]
  rw [hLength]
  exact (measurePreserving_fst (μ := poissonMeasure (rate * mass μ))
    (ν := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond μ Set.univ))).map_eq

theorem fixedLaw_univ (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    fixedLaw μ n Set.univ = (μ Set.univ) ^ n := by
  rw [fixedLaw, Measure.map_apply (measurable_vectorList n) MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ]
  simp

theorem fixedLaw_nil (μ : Measure E) : fixedLaw μ 0 = Measure.dirac [] := by
  have hv : vectorList (E := E) 0 = fun _ : Fin 0 → E => [] := by
    funext marks; simp [vectorList]
  rw [fixedLaw, hv, Measure.map_const, Measure.pi_empty_univ, one_smul]

theorem fixedLaw_zero_pos (n : ℕ) (hn : 0 < n) : fixedLaw (0 : Measure E) n = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [fixedLaw_univ]
  simp [Nat.ne_of_gt hn]

theorem law_zero_marks (rate : ℝ≥0) : law rate (0 : Measure E) = Measure.dirac [] := by
  ext s hs
  rw [law, Measure.sum_apply _ hs, tsum_eq_single 0 (by
    intro n hn
    rw [fixedLaw_zero_pos n (by omega)]
    simp)]
  simp [weight, fixedLaw_nil]

theorem law_probability_all (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] :
    IsProbabilityMeasure (law rate μ) := by
  by_cases hμ : μ Set.univ = 0
  · have he : μ = 0 := Measure.measure_univ_eq_zero.mp hμ
    rw [he, law_zero_marks]
    infer_instance
  · exact law_probability rate μ hμ

theorem law_zero_rate (μ : Measure E) [IsFiniteMeasure μ] : law 0 μ = Measure.dirac [] := by
  ext s hs
  rw [law, Measure.sum_apply _ hs, tsum_eq_single 0 (by
    intro n hn
    simp [weight, hn])]
  simp [weight, fixedLaw_nil]

end ButterflyQueues.PoissonPatternNormalize
