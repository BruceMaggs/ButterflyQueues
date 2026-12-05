module
public import ButterflyQueues.PoissonPayloadKernel
public import ButterflyQueues.PoissonRemainingKernel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonPayloadRemaining
open PoissonPattern PoissonPayloadKernel
variable {P : Type*} [MeasurableSpace P] [Inhabited P]
local instance : Inhabited unitInterval := ⟨0⟩

def remaining (a : unitInterval) (ν : Measure P) : Measure (Mark P) :=
  (PoissonRemainingKernel.remaining a).prod ν

def normalized (a : unitInterval) (ν : Measure P) : Measure (Mark P) :=
  (PoissonRemainingKernel.normalized a).prod ν

theorem product_later_complement (τ : Measure unitInterval) [SFinite τ]
    (ν : Measure P) [IsProbabilityMeasure ν] (x : Mark P) :
    (τ.prod ν).real (later x)ᶜ = τ.real (Set.Iic x.1) := by
  have hSet : (later x)ᶜ = Set.Iic x.1 ×ˢ (Set.univ : Set P) := by
    ext y
    simp [later]
  rw [hSet]
  change ((τ.prod ν) (Set.Iic x.1 ×ˢ Set.univ)).toReal = _
  rw [Measure.prod_prod, measure_univ, mul_one]
  rfl

theorem product_later_restrict (τ : Measure unitInterval) [SFinite τ]
    (ν : Measure P) [SFinite ν] (x : Mark P) :
    (τ.prod ν).restrict (later x) = (τ.restrict (Set.Ioi x.1)).prod ν := by
  have hSet : later x = Set.Ioi x.1 ×ˢ (Set.univ : Set P) := by
    ext y
    simp [later]
  rw [hSet, ← Measure.prod_restrict, Measure.restrict_univ]

theorem normalized_eq_smul (a : unitInterval) (ha : a < 1) (ν : Measure P) [SFinite ν] :
    normalized a ν = (((PoissonRemainingKernel.length a)⁻¹ : ℝ≥0) : ℝ≥0∞) • remaining a ν := by
  rw [normalized, remaining, PoissonRemainingKernel.normalized_eq_smul a ha, Measure.prod_smul_left]

theorem normalized_remaining_law (rate : ℝ≥0) (a : unitInterval) (ha : a < 1)
    (ν : Measure P) [IsProbabilityMeasure ν] (x : Mark P) (hx : a < x.1) :
    law (rate * PoissonRemainingKernel.length a) ((normalized a ν).restrict (later x)) =
      law rate (remaining x.1 ν) := by
  have := PoissonRemainingKernel.normalized_probability a ha
  rw [normalized, product_later_restrict, PoissonRemainingKernel.normalized_eq_smul a ha,
    Measure.restrict_smul, PoissonRemainingKernel.remaining_restrict a x.1 hx,
    Measure.prod_smul_left, PoissonPatternScale.law_smul]
  congr 1
  exact mul_inv_cancel_right₀ (ne_of_gt (PoissonRemainingKernel.length_pos a ha)) rate

def cloudLaw (rate : ℝ≥0) (a : unitInterval) (ν : Measure P) : Measure (Cloud P) :=
  PoissonCloud.law (rate * PoissonRemainingKernel.length a) (normalized a ν)

/-- Earliest marked interruption in the remaining own-service interval.
The child payload is retained jointly with the full remaining pattern. -/
theorem first_kernel (rate : ℝ≥0) (a : unitInterval) (ha : a < 1)
    (ν : Measure P) [IsProbabilityMeasure ν]
    (F : Mark P × List (Mark P) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, firstObservation F sample ∂cloudLaw rate a ν) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (x, list) ∂law rate (remaining x.1 ν) ∂remaining a ν := by
  have := PoissonRemainingKernel.normalized_probability a ha
  rw [cloudLaw, normalized, chronological_first_general _ _ ν F hF]
  simp_rw [product_later_complement]
  let H : Mark P → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-((rate * PoissonRemainingKernel.length a : ℝ≥0) : ℝ) *
      (PoissonRemainingKernel.normalized a).real (Set.Iic x.1))) *
        ∫⁻ list, F (x, list) ∂law (rate * PoissonRemainingKernel.length a)
          ((normalized a ν).restrict (later x))
  have hOuter : (∫⁻ x, H x ∂normalized a ν) =
      (PoissonRemainingKernel.length a : ℝ≥0∞)⁻¹ * ∫⁻ x, H x ∂remaining a ν := by
    rw [normalized_eq_smul a ha ν, lintegral_smul_measure,
      ENNReal.coe_inv (ne_of_gt (PoissonRemainingKernel.length_pos a ha))]
    rfl
  change ENNReal.ofReal ((rate * PoissonRemainingKernel.length a : ℝ≥0) : ℝ) *
    (∫⁻ x, H x ∂normalized a ν) = _
  rw [hOuter, ← mul_assoc]
  have hCoefficient : ENNReal.ofReal ((rate * PoissonRemainingKernel.length a : ℝ≥0) : ℝ) *
      (PoissonRemainingKernel.length a : ℝ≥0∞)⁻¹ = ENNReal.ofReal (rate : ℝ) := by
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast ne_of_gt (PoissonRemainingKernel.length_pos a ha))
        (by simp), mul_one, ENNReal.ofReal_coe_nnreal]
  rw [hCoefficient]
  congr 1
  apply lintegral_congr_ae
  have hTime : ∀ᵐ x ∂remaining a ν, a < x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hTime] with x hx
  unfold H
  rw [normalized_remaining_law rate a ha ν x hx, PoissonRemainingKernel.normalized_cdf a x.1 ha hx]
  congr 1
  congr 1
  have hLen : (PoissonRemainingKernel.length a : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (PoissonRemainingKernel.length_pos a ha)
  simp only [NNReal.coe_mul]
  field_simp

theorem empty_mass (rate : ℝ≥0) (a : unitInterval) (ha : a < 1)
    (ν : Measure P) [IsProbabilityMeasure ν] :
    cloudLaw rate a ν {sample | sample.1 = 0} =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) := by
  have := PoissonRemainingKernel.normalized_probability a ha
  have : IsProbabilityMeasure (normalized a ν) := by unfold normalized; infer_instance
  have hp : MeasurePreserving (Prod.fst : Cloud P → ℕ) (cloudLaw rate a ν)
      (poissonMeasure (rate * PoissonRemainingKernel.length a)) := measurePreserving_fst
  change cloudLaw rate a ν (Prod.fst ⁻¹' ({0} : Set ℕ)) = _
  rw [hp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet, poissonMeasure_singleton]
  have hRate : ((rate * PoissonRemainingKernel.length a : ℝ≥0) : ℝ) =
      (rate : ℝ) * (1 - (a : ℝ)) := rfl
  simp only [hRate, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, neg_mul]

abbrev Event (P : Type*) := Unit ⊕ (Mark P × List (Mark P))

def firstEvent (sample : Cloud P) : Event P :=
  if sample.1 = 0 then Sum.inl () else Sum.inr (firstDatum sample)

theorem measurable_firstEvent : Measurable (firstEvent : Cloud P → Event P) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
    (measurable_inr.comp measurable_firstDatum)

/-- Complete marked first-event kernel, including the completion atom. -/
theorem first_event_kernel (rate : ℝ≥0) (a : unitInterval) (ha : a < 1)
    (ν : Measure P) [IsProbabilityMeasure ν] (F : Event P → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, F (firstEvent sample) ∂cloudLaw rate a ν) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F (Sum.inl ()) +
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (Sum.inr (x, list)) ∂law rate (remaining x.1 ν) ∂remaining a ν := by
  have hEmpty : MeasurableSet {sample : Cloud P | sample.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hSplit : (fun sample => F (firstEvent sample)) =
      (fun sample => ({sample : Cloud P | sample.1 = 0}.indicator (fun _ => F (Sum.inl ()))) sample +
        firstObservation (fun pair => F (Sum.inr pair)) sample) := by
    funext sample
    by_cases hz : sample.1 = 0 <;> simp [firstEvent, firstObservation, hz]
  rw [hSplit, lintegral_add_left (measurable_const.indicator hEmpty), lintegral_indicator hEmpty,
    lintegral_const, Measure.restrict_apply_univ, empty_mass rate a ha ν]
  rw [first_kernel rate a ha ν (fun pair => F (Sum.inr pair)) (hF.comp measurable_inr)]
  rw [mul_comm (F (Sum.inl ()))]

end ButterflyQueues.PoissonPayloadRemaining
