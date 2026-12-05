module
public import ButterflyQueues.PoissonPatternScale
public import ButterflyQueues.PoissonGeneralKernel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonRemainingKernel
open PoissonPattern PoissonPatternNormalize PoissonMinimum
local instance : Inhabited unitInterval := ⟨0⟩

def remaining (a : unitInterval) : Measure unitInterval :=
  (volume : Measure unitInterval).restrict (Set.Ioi a)
def normalized (a : unitInterval) : Measure unitInterval := ProbabilityTheory.cond (remaining a) Set.univ
def length (a : unitInterval) : ℝ≥0 := ⟨1 - (a : ℝ), sub_nonneg.mpr a.property.2⟩

instance (a : unitInterval) : IsFiniteMeasure (remaining a) := by unfold remaining; infer_instance
instance (a : unitInterval) : NullSingletonClass (remaining a) := by unfold remaining; infer_instance
instance (a : unitInterval) : NullSingletonClass (normalized a) := by
  constructor
  intro x
  simp [normalized, ProbabilityTheory.cond, Measure.restrict_univ, smul_apply]

theorem remaining_mass (a : unitInterval) : mass (remaining a) = length a := by
  apply NNReal.coe_injective
  change (remaining a).real Set.univ = 1 - (a : ℝ)
  simp only [remaining, measureReal_def, Measure.restrict_apply_univ, unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2)]

theorem length_pos (a : unitInterval) (ha : a < 1) : 0 < length a := by
  change (0 : ℝ) < 1 - (a : ℝ)
  exact sub_pos.mpr ha

theorem remaining_nonzero (a : unitInterval) (ha : a < 1) : remaining a Set.univ ≠ 0 := by
  rw [← mass_coe, remaining_mass]
  exact_mod_cast ne_of_gt (length_pos a ha)

theorem normalized_probability (a : unitInterval) (ha : a < 1) : IsProbabilityMeasure (normalized a) :=
  ProbabilityTheory.cond_isProbabilityMeasure (remaining_nonzero a ha)

theorem normalized_eq_smul (a : unitInterval) (ha : a < 1) :
    normalized a = (((length a)⁻¹ : ℝ≥0) : ℝ≥0∞) • remaining a := by
  have hLen : length a ≠ 0 := ne_of_gt (length_pos a ha)
  unfold normalized ProbabilityTheory.cond
  rw [Measure.restrict_univ, ← mass_coe, remaining_mass]
  congr 1
  exact (ENNReal.coe_inv hLen).symm

theorem remaining_restrict (a x : unitInterval) (hx : a < x) :
    (remaining a).restrict (Set.Ioi x) = remaining x := by
  unfold remaining
  rw [Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx.le)]

theorem remaining_cdf (a x : unitInterval) (hx : a < x) :
    (remaining a).real (Set.Iic x) = (x : ℝ) - (a : ℝ) := by
  rw [remaining, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have he : Set.Iic x ∩ Set.Ioi a = Set.Ioc a x := by
    ext y
    change (y ≤ x ∧ a < y) ↔ (a < y ∧ y ≤ x)
    exact and_comm
  rw [he, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le)]

theorem normalized_cdf (a x : unitInterval) (ha : a < 1) (hx : a < x) :
    (normalized a).real (Set.Iic x) = (length a : ℝ)⁻¹ * ((x : ℝ) - (a : ℝ)) := by
  rw [normalized_eq_smul a ha]
  simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, NNReal.coe_inv]
  exact congrArg (fun r => (length a : ℝ)⁻¹ * r) (remaining_cdf a x hx)

theorem normalized_remaining_law (rate : ℝ≥0) (a x : unitInterval) (ha : a < 1) (hx : a < x) :
    law (rate * length a) ((normalized a).restrict (Set.Ioi x)) = law rate (remaining x) := by
  rw [normalized_eq_smul a ha, Measure.restrict_smul, remaining_restrict a x hx]
  have hLen : length a ≠ 0 := ne_of_gt (length_pos a ha)
  rw [PoissonPatternScale.law_smul]
  congr 1
  exact mul_inv_cancel_right₀ hLen rate

def cloudLaw (rate : ℝ≥0) (a : unitInterval) : Measure PoissonFirstKernel.Cloud :=
  PoissonCloud.law (rate * length a) (normalized a)

theorem first_kernel (rate : ℝ≥0) (a : unitInterval) (ha : a < 1)
    (F : unitInterval × List unitInterval → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, firstObservation F sample ∂cloudLaw rate a) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (x, list) ∂law rate (remaining x) ∂remaining a := by
  have := normalized_probability a ha
  rw [cloudLaw, PoissonGeneralKernel.chronological_first_kernel _ _ F hF]
  let H : unitInterval → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-((rate * length a : ℝ≥0) : ℝ) * (normalized a).real (Set.Iic x))) *
      ∫⁻ list, F (x, list) ∂law (rate * length a) ((normalized a).restrict (Set.Ioi x))
  have hOuter : (∫⁻ x, H x ∂normalized a) = (length a : ℝ≥0∞)⁻¹ * ∫⁻ x, H x ∂remaining a := by
    rw [normalized_eq_smul a ha, lintegral_smul_measure]
    rw [ENNReal.coe_inv (ne_of_gt (length_pos a ha))]
    rfl
  change ENNReal.ofReal ((rate * length a : ℝ≥0) : ℝ) * (∫⁻ x, H x ∂normalized a) = _
  rw [hOuter, ← mul_assoc]
  have hCoefficient : ENNReal.ofReal ((rate * length a : ℝ≥0) : ℝ) * (length a : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (rate : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast ne_of_gt (length_pos a ha)) (by simp), mul_one,
      ENNReal.ofReal_coe_nnreal]
  rw [hCoefficient]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change a < x at hx
  unfold H
  rw [normalized_remaining_law rate a x ha hx, normalized_cdf a x ha hx]
  congr 1
  congr 1
  have hLen : (length a : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (length_pos a ha)
  simp only [NNReal.coe_mul]
  field_simp

theorem empty_mass (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) :
    cloudLaw rate a {sample | sample.1 = 0} =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) := by
  have := normalized_probability a ha
  have hp : MeasurePreserving (Prod.fst : PoissonFirstKernel.Cloud → ℕ) (cloudLaw rate a)
      (poissonMeasure (rate * length a)) :=
    measurePreserving_fst (μ := poissonMeasure (rate * length a))
      (ν := Measure.infinitePi (fun _ : ℕ => normalized a))
  change cloudLaw rate a (Prod.fst ⁻¹' ({0} : Set ℕ)) = _
  have hZero : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton 0
  rw [hp.measure_preimage hZero.nullMeasurableSet, poissonMeasure_singleton]
  have hRate : ((rate * length a : ℝ≥0) : ℝ) = (rate : ℝ) * (1 - (a : ℝ)) := rfl
  simp only [hRate, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, neg_mul]

abbrev Event := Unit ⊕ (unitInterval × List unitInterval)

def firstEvent (sample : PoissonFirstKernel.Cloud) : Event :=
  if sample.1 = 0 then Sum.inl () else Sum.inr (firstDatum sample)

theorem measurable_firstEvent : Measurable firstEvent :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    (measurable_inr.comp measurable_firstDatum)

/-- Complete own-service first-event kernel, retaining the no-interruption
completion atom as well as the next mark and its full remaining cloud. -/
theorem first_event_kernel (rate : ℝ≥0) (a : unitInterval) (ha : a < 1)
    (F : Event → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, F (firstEvent sample) ∂cloudLaw rate a) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F (Sum.inl ()) +
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (Sum.inr (x, list)) ∂law rate (remaining x) ∂remaining a := by
  have hEmpty : MeasurableSet {sample : PoissonFirstKernel.Cloud | sample.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hSplit : (fun sample => F (firstEvent sample)) =
      (fun sample => ({sample : PoissonFirstKernel.Cloud | sample.1 = 0}.indicator (fun _ => F (Sum.inl ()))) sample +
        firstObservation (fun pair => F (Sum.inr pair)) sample) := by
    funext sample
    by_cases hz : sample.1 = 0 <;> simp [firstEvent, firstObservation, hz]
  rw [hSplit, lintegral_add_left (measurable_const.indicator hEmpty)]
  rw [lintegral_indicator hEmpty, lintegral_const, Measure.restrict_apply_univ, empty_mass rate a ha]
  rw [first_kernel rate a ha (fun pair => F (Sum.inr pair)) (hF.comp measurable_inr)]
  rw [mul_comm (F (Sum.inl ()))]

theorem remaining_one : remaining 1 = 0 := by
  simp [remaining]

theorem completed_pattern (rate : ℝ≥0) : law rate (remaining 1) = Measure.dirac [] := by
  rw [remaining_one, law_zero_marks]

theorem exponential_survival {rate : ℝ} (hr : 0 < rate) (threshold : ℝ) (ht : 0 ≤ threshold) :
    expMeasure rate (Set.Ici threshold) = ENNReal.ofReal (Real.exp (-rate * threshold)) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := ExponentialRestart.survival_mass (Measure.dirac ()) hr (fun _ : Unit => threshold)
    measurable_const (fun _ => ht)
  rw [Measure.prod_apply (ExponentialRestart.measurableSet_survive measurable_const),
    withDensity_apply _ MeasurableSet.univ] at h
  simp only [Measure.restrict_univ, lintegral_dirac, ExponentialRestart.weight] at h
  exact h

/-- The completion atom in the remaining-cloud model is exactly the
completion event under the actual external exponential arrival clock. -/
theorem completion_eq_external {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval) (ha : a < 1) :
    cloudLaw rate a {sample | sample.1 = 0} = expMeasure (rate : ℝ) (Set.Ici (1 - (a : ℝ))) := by
  rw [empty_mass rate a ha]
  exact (exponential_survival (rate := (rate : ℝ)) (show (0 : ℝ) < rate from hr)
    _ (sub_nonneg.mpr a.property.2)).symm

end ButterflyQueues.PoissonRemainingKernel
