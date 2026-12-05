module
public import ButterflyQueues.ExponentialOrigin
public import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace ButterflyQueues.ExponentialRestart

variable {Ω : Type*} [MeasurableSpace Ω]

def survive (threshold : Ω → ℝ) : Set (Ω × ℝ) := {pair | threshold pair.1 ≤ pair.2}
def addThreshold (threshold : Ω → ℝ) (pair : Ω × ℝ) : Ω × ℝ := (pair.1, pair.2 + threshold pair.1)
def residual (threshold : Ω → ℝ) (pair : Ω × ℝ) : Ω × ℝ := (pair.1, pair.2 - threshold pair.1)
def weight (rate : ℝ) (threshold : Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-rate * threshold ω))
def density (rate : ℝ) (threshold : Ω → ℝ) (pair : Ω × ℝ) : ℝ≥0∞ :=
  (survive threshold).indicator (fun pair => exponentialPDF rate pair.2) pair

theorem measurableSet_survive {threshold : Ω → ℝ} (hc : Measurable threshold) :
    MeasurableSet (survive threshold) := measurableSet_le (hc.comp measurable_fst) measurable_snd

theorem measurable_addThreshold {threshold : Ω → ℝ} (hc : Measurable threshold) : Measurable (addThreshold threshold) :=
  measurable_fst.prodMk (measurable_snd.add (hc.comp measurable_fst))

theorem measurable_residual {threshold : Ω → ℝ} (hc : Measurable threshold) : Measurable (residual threshold) :=
  measurable_fst.prodMk (measurable_snd.sub (hc.comp measurable_fst))

theorem measurable_weight (rate : ℝ) {threshold : Ω → ℝ} (hc : Measurable threshold) : Measurable (weight rate threshold) :=
  (hc.const_mul (-rate)).exp.ennreal_ofReal

theorem measurable_density (rate : ℝ) {threshold : Ω → ℝ} (hc : Measurable threshold) : Measurable (density rate threshold) :=
  ((measurable_exponentialPDFReal rate).ennreal_ofReal.comp measurable_snd).indicator (measurableSet_survive hc)

omit [MeasurableSpace Ω] in
theorem density_addThreshold {rate : ℝ} (_hr : 0 < rate) (threshold : Ω → ℝ)
    (hNonneg : ∀ ω, 0 ≤ threshold ω) (pair : Ω × ℝ) :
    density rate threshold (addThreshold threshold pair) = weight rate threshold pair.1 * exponentialPDF rate pair.2 := by
  rcases pair with ⟨ω, gap⟩
  by_cases hg : 0 ≤ gap
  · have hSet : addThreshold threshold (ω, gap) ∈ survive threshold := by
      change threshold ω ≤ gap + threshold ω
      linarith
    rw [density, Set.indicator_of_mem hSet]
    change exponentialPDF rate (gap + threshold ω) = _
    rw [exponentialPDF_of_nonneg (add_nonneg hg (hNonneg ω)), exponentialPDF_of_nonneg hg,
      weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hExp : Real.exp (-(rate * (gap + threshold ω))) =
        Real.exp (-rate * threshold ω) * Real.exp (-(rate * gap)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    ring
  · have hSet : addThreshold threshold (ω, gap) ∉ survive threshold := by
      change ¬threshold ω ≤ gap + threshold ω
      linarith
    rw [density, Set.indicator_of_notMem hSet, exponentialPDF_of_neg (lt_of_not_ge hg), mul_zero]

/-- Full joint memorylessness at a past-measurable random threshold. The
past is reweighted by the survival probability; the residual clock is an
independent fresh exponential. This is a measure identity, not just a tail
probability or an assumed conditional-independence certificate. -/
theorem residual_joint_law (μ : Measure Ω) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω) :
    (((μ.prod (expMeasure rate)).restrict (survive threshold)).map (residual threshold)) =
      (μ.withDensity (weight rate threshold)).prod (expMeasure rate) := by
  have hPDF : Measurable (exponentialPDF rate) := (measurable_exponentialPDFReal rate).ennreal_ofReal
  have hShift : MeasurePreserving (addThreshold threshold)
      (μ.prod (volume : Measure ℝ)) (μ.prod volume) := by
    change MeasurePreserving (fun pair : Ω × ℝ => (pair.1, pair.2 + threshold pair.1))
      (μ.prod volume) (μ.prod volume)
    simpa only [id_eq] using (MeasurePreserving.id μ).skew_product
      (μc := (volume : Measure ℝ)) (μd := volume)
      (g := fun ω t => t + threshold ω) (measurable_snd.add (hc.comp measurable_fst))
      (Filter.Eventually.of_forall (fun ω => (measurePreserving_add_right volume (threshold ω)).map_eq))
  have hSource : (μ.withDensity (weight rate threshold)).prod (expMeasure rate) =
      (μ.prod (volume : Measure ℝ)).withDensity (density rate threshold ∘ addThreshold threshold) := by
    change (μ.withDensity (weight rate threshold)).prod (volume.withDensity (exponentialPDF rate)) = _
    rw [prod_withDensity (measurable_weight rate hc) hPDF]
    congr 1
    funext pair
    exact (density_addThreshold hr threshold hNonneg pair).symm
  have hTarget : ((μ.prod (expMeasure rate)).restrict (survive threshold)) =
      (μ.prod (volume : Measure ℝ)).withDensity (density rate threshold) := by
    change (μ.prod (volume.withDensity (exponentialPDF rate))).restrict _ = _
    rw [prod_withDensity_right hPDF, restrict_withDensity (measurableSet_survive hc),
      ← withDensity_indicator (measurableSet_survive hc)]
    rfl
  have hAdd : ((μ.withDensity (weight rate threshold)).prod (expMeasure rate)).map (addThreshold threshold) =
      ((μ.prod (expMeasure rate)).restrict (survive threshold)) := by
    rw [hSource, ExponentialOrigin.map_withDensity_comp _ _ (measurable_addThreshold hc)
      _ (measurable_density rate hc), hShift.map_eq, hTarget]
  have h := congrArg (fun law : Measure (Ω × ℝ) => law.map (residual threshold)) hAdd
  rw [Measure.map_map (measurable_residual hc) (measurable_addThreshold hc),
    show residual threshold ∘ addThreshold threshold = id by
      funext pair; apply Prod.ext; rfl; change pair.2 + threshold pair.1 - threshold pair.1 = pair.2; ring,
    Measure.map_id] at h
  exact h.symm

theorem survival_mass (μ : Measure Ω) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω) :
    (μ.prod (expMeasure rate)) (survive threshold) =
      (μ.withDensity (weight rate threshold)) Set.univ := by
  have := isProbabilityMeasure_expMeasure hr
  have h := congrArg (fun law : Measure (Ω × ℝ) => law Set.univ)
    (residual_joint_law μ hr threshold hc hNonneg)
  have hLeft : ((((μ.prod (expMeasure rate)).restrict (survive threshold)).map
      (residual threshold)) Set.univ) = (μ.prod (expMeasure rate)) (survive threshold) := by
    rw [Measure.map_apply (measurable_residual hc) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hRight : ((μ.withDensity (weight rate threshold)).prod (expMeasure rate)) Set.univ =
      (μ.withDensity (weight rate threshold)) Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod,
      show (expMeasure rate) Set.univ = 1 from measure_univ, mul_one]
  rw [hLeft, hRight] at h
  exact h

/-- Normalized conditional version. Only the history law changes upon
conditioning on survival; the residual is still a fresh exponential. -/
theorem conditional_joint_law (μ : Measure Ω) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω) :
    (ProbabilityTheory.cond (μ.prod (expMeasure rate)) (survive threshold)).map (residual threshold) =
      (ProbabilityTheory.cond (μ.withDensity (weight rate threshold)) Set.univ).prod (expMeasure rate) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_residual hc).aemeasurable,
    residual_joint_law μ hr threshold hc hNonneg,
    ProbabilityTheory.cond, Measure.restrict_univ, Measure.prod_smul_left,
    survival_mass μ hr threshold hc hNonneg]

/-- The restart retains an entire independent future sample, such as the
infinite sequence of as-yet unused exponential gaps. It remains independent
of both the history and the fresh residual clock. -/
theorem residual_joint_law_with_tail {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite μ] [SFinite ν] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω) :
    ((((μ.prod ν).prod (expMeasure rate)).restrict (survive (threshold ∘ Prod.fst))).map
      (residual (threshold ∘ Prod.fst))) =
        ((μ.withDensity (weight rate threshold)).prod ν).prod (expMeasure rate) := by
  have h := residual_joint_law (μ.prod ν) hr (threshold ∘ Prod.fst)
    (hc.comp measurable_fst) (fun pair => hNonneg pair.1)
  have hPrior : (μ.prod ν).withDensity (weight rate (threshold ∘ Prod.fst)) =
      (μ.withDensity (weight rate threshold)).prod ν := by
    rw [prod_withDensity_left (measurable_weight rate hc)]
    rfl
  rw [hPrior] at h
  exact h

theorem conditional_joint_law_with_tail {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite μ] [IsProbabilityMeasure ν] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω) :
    (ProbabilityTheory.cond ((μ.prod ν).prod (expMeasure rate))
      (survive (threshold ∘ Prod.fst))).map (residual (threshold ∘ Prod.fst)) =
        ((ProbabilityTheory.cond (μ.withDensity (weight rate threshold)) Set.univ).prod ν).prod (expMeasure rate) := by
  have h := conditional_joint_law (μ.prod ν) hr (threshold ∘ Prod.fst)
    (hc.comp measurable_fst) (fun pair => hNonneg pair.1)
  have hPrior : (μ.prod ν).withDensity (weight rate (threshold ∘ Prod.fst)) =
      (μ.withDensity (weight rate threshold)).prod ν := by
    rw [prod_withDensity_left (measurable_weight rate hc)]
    rfl
  rw [hPrior] at h
  have hConditional : ProbabilityTheory.cond ((μ.withDensity (weight rate threshold)).prod ν) Set.univ =
      (ProbabilityTheory.cond (μ.withDensity (weight rate threshold)) Set.univ).prod ν := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.restrict_univ,
      Measure.restrict_univ, Measure.prod_smul_left]
    congr 1
    rw [← Set.univ_prod_univ, Measure.prod_prod, show ν Set.univ = 1 from measure_univ, mul_one]
  rw [hConditional] at h
  exact h

/-- A completed service may update the retained history measurably. The
whole future sequence and the residual exponential remain independent of
that updated history under the normalized conditional law. -/
theorem conditional_update_with_tail {Ξ Γ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite μ] [IsProbabilityMeasure ν] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω)
    (update : Ω → Γ) (hu : Measurable update) :
    (ProbabilityTheory.cond ((μ.prod ν).prod (expMeasure rate)) (survive (threshold ∘ Prod.fst))).map
      (fun pair : (Ω × Ξ) × ℝ => ((update pair.1.1, pair.1.2), pair.2 - threshold pair.1.1)) =
        (((ProbabilityTheory.cond (μ.withDensity (weight rate threshold)) Set.univ).map update).prod ν).prod (expMeasure rate) := by
  have := isProbabilityMeasure_expMeasure hr
  let post : (Ω × Ξ) × ℝ → (Γ × Ξ) × ℝ := Prod.map (Prod.map update id) id
  have hPost : Measurable post := (hu.prodMap measurable_id).prodMap measurable_id
  have h := congrArg (fun law : Measure ((Ω × Ξ) × ℝ) => law.map post)
    (conditional_joint_law_with_tail μ ν hr threshold hc hNonneg)
  rw [Measure.map_map hPost (measurable_residual (hc.comp measurable_fst))] at h
  have hProduct :
      ((((ProbabilityTheory.cond (μ.withDensity (weight rate threshold)) Set.univ).prod ν).prod
        (expMeasure rate)).map post) =
      (((ProbabilityTheory.cond (μ.withDensity (weight rate threshold)) Set.univ).map update).prod ν).prod
        (expMeasure rate) := by
    change Measure.map (Prod.map (Prod.map update id) id) _ = _
    rw [← Measure.map_prod_map _ _ (hu.prodMap measurable_id) measurable_id, Measure.map_id,
      ← Measure.map_prod_map _ _ hu measurable_id, Measure.map_id]
  rw [hProduct] at h
  exact h

/-- Unnormalized history update, suitable for composing and summing
disjoint event histories without discarding their probabilities. -/
theorem update_with_tail {Ξ Γ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite μ] [SFinite ν] {rate : ℝ} (hr : 0 < rate)
    (threshold : Ω → ℝ) (hc : Measurable threshold) (hNonneg : ∀ ω, 0 ≤ threshold ω)
    (update : Ω → Γ) (hu : Measurable update) :
    ((((μ.prod ν).prod (expMeasure rate)).restrict (survive (threshold ∘ Prod.fst))).map
      (fun pair : (Ω × Ξ) × ℝ => ((update pair.1.1, pair.1.2), pair.2 - threshold pair.1.1))) =
        (((μ.withDensity (weight rate threshold)).map update).prod ν).prod (expMeasure rate) := by
  have := isProbabilityMeasure_expMeasure hr
  let post : (Ω × Ξ) × ℝ → (Γ × Ξ) × ℝ := Prod.map (Prod.map update id) id
  have hPost : Measurable post := (hu.prodMap measurable_id).prodMap measurable_id
  have h := congrArg (fun law : Measure ((Ω × Ξ) × ℝ) => law.map post)
    (residual_joint_law_with_tail μ ν hr threshold hc hNonneg)
  rw [Measure.map_map hPost (measurable_residual (hc.comp measurable_fst))] at h
  have hProduct : ((((μ.withDensity (weight rate threshold)).prod ν).prod
      (expMeasure rate)).map post) =
      (((μ.withDensity (weight rate threshold)).map update).prod ν).prod (expMeasure rate) := by
    change Measure.map (Prod.map (Prod.map update id) id) _ = _
    rw [← Measure.map_prod_map _ _ (hu.prodMap measurable_id) measurable_id, Measure.map_id,
      ← Measure.map_prod_map _ _ hu measurable_id, Measure.map_id]
  rw [hProduct] at h
  exact h

end ButterflyQueues.ExponentialRestart
