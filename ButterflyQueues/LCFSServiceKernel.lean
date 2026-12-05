module
public import ButterflyQueues.LCFSArrivalClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSServiceKernel
open PoissonPattern PoissonRemainingKernel LCFSArrivalClock

theorem remaining_pattern_reweight (rate : ℝ≥0) (x : unitInterval) :
    law rate (remaining x) = ENNReal.ofReal (Real.exp ((rate : ℝ) * (x : ℝ))) •
      (law rate (volume : Measure unitInterval)).restrict (inside (Set.Ioi x)) := by
  have h := restrict_inside rate (volume : Measure unitInterval) (s := Set.Ioi x) measurableSet_Ioi
  have hComplement : (volume : Measure unitInterval).real (Set.Ioi x)ᶜ = (x : ℝ) := by
    rw [Set.compl_Ioi]
    change ((volume : Measure unitInterval) (Set.Iic x)).toReal = _
    rw [unitInterval.volume_Iic, ENNReal.toReal_ofReal x.property.1]
  rw [hComplement] at h
  have hProduct : ENNReal.ofReal (Real.exp ((rate : ℝ) * (x : ℝ))) *
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show (rate : ℝ) * (x : ℝ) + -(rate : ℝ) * (x : ℝ) = 0 by ring,
      Real.exp_zero, ENNReal.ofReal_one]
  have hScaled := congrArg (fun μ : Measure (List unitInterval) =>
    ENNReal.ofReal (Real.exp ((rate : ℝ) * (x : ℝ))) • μ) h
  rw [smul_smul, hProduct, one_smul] at hScaled
  exact hScaled.symm

def resumeIntegral (rate : ℝ≥0) (F : unitInterval × List unitInterval → ℝ≥0∞) (x : unitInterval) : ℝ≥0∞ :=
  ∫⁻ list, F (x, list) ∂law rate (remaining x)

theorem measurable_resumeIntegral (rate : ℝ≥0)
    {F : unitInterval × List unitInterval → ℝ≥0∞} (hF : Measurable F) :
    Measurable (resumeIntegral rate F) := by
  have : IsProbabilityMeasure (law rate (volume : Measure unitInterval)) :=
    PoissonPatternNormalize.law_probability_all _ _
  have hInner : Measurable (fun x : unitInterval => ∫⁻ list,
      PoissonFirstKernel.restrictedTest F (x, list) ∂law rate (volume : Measure unitInterval)) :=
    (hF.indicator PoissonFirstKernel.measurableSet_above).lintegral_prod_right'
  have hFactor : Measurable (fun x : unitInterval => ENNReal.ofReal (Real.exp ((rate : ℝ) * (x : ℝ)))) :=
    (measurable_subtypeVal.const_mul (rate : ℝ)).exp.ennreal_ofReal
  have hFormula : resumeIntegral rate F = fun x : unitInterval =>
      ENNReal.ofReal (Real.exp ((rate : ℝ) * (x : ℝ))) * ∫⁻ list,
        PoissonFirstKernel.restrictedTest F (x, list) ∂law rate (volume : Measure unitInterval) := by
    funext x
    rw [resumeIntegral, remaining_pattern_reweight, lintegral_smul_measure]
    congr 1
    rw [← lintegral_indicator (measurableSet_inside measurableSet_Ioi)]
    apply lintegral_congr
    intro list
    exact (PoissonFirstKernel.restrictedTest_apply F x list).symm
  rw [hFormula]
  exact hFactor.mul hInner

/-- The external exponential arrival branch and the Poisson remaining
cloud branch agree jointly for any measurable test of the next mark and
all remaining marks. -/
theorem arrival_integral {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval)
    (F : unitInterval × List unitInterval → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, resumeIntegral rate F (mark a gap)
      ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ)))) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x : ℝ) - (a : ℝ)))) * resumeIntegral rate F x ∂remaining a := by
  have hG := measurable_resumeIntegral rate hF
  calc
    _ = ∫⁻ x, resumeIntegral rate F x
        ∂((expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ)))).map (mark a) :=
      (lintegral_map hG (measurable_mark a)).symm
    _ = ∫⁻ x, resumeIntegral rate F x ∂(remaining a).withDensity
        (fun x => density (rate : ℝ) (a : ℝ) (x : ℝ)) := by
      rw [arrival_mark_law (show (0 : ℝ) < rate from hr)]
    _ = ∫⁻ x : unitInterval, density (rate : ℝ) (a : ℝ) (x : ℝ) * resumeIntegral rate F x ∂remaining a :=
      lintegral_withDensity_eq_lintegral_mul _ ((measurable_density _ _).comp measurable_subtypeVal) hG
    _ = _ := by
      have hDensity (x : unitInterval) : density (rate : ℝ) (a : ℝ) (x : ℝ) =
          ENNReal.ofReal (rate : ℝ) * ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x : ℝ) - (a : ℝ)))) :=
        ENNReal.ofReal_mul rate.property
      simp_rw [hDensity, mul_assoc]
      exact lintegral_const_mul' _ _ (by simp)

def sourceStep (rate : ℝ≥0) (a : unitInterval) (F : Event → ℝ≥0∞) (gap : ℝ) : ℝ≥0∞ :=
  if 1 - (a : ℝ) ≤ gap then F (Sum.inl ())
  else resumeIntegral rate (fun pair => F (Sum.inr pair)) (mark a gap)

theorem measurable_sourceStep (rate : ℝ≥0) (a : unitInterval)
    {F : Event → ℝ≥0∞} (hF : Measurable F) : Measurable (sourceStep rate a F) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    ((measurable_resumeIntegral rate (hF.comp measurable_inr)).comp (measurable_mark a))

theorem source_event_kernel {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval)
    (F : Event → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, sourceStep rate a F gap ∂expMeasure (rate : ℝ)) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F (Sum.inl ()) +
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (Sum.inr (x, list)) ∂law rate (remaining x) ∂remaining a := by
  have hSplit : sourceStep rate a F = fun gap : ℝ =>
      (Set.Ici (1 - (a : ℝ))).indicator (fun _ => F (Sum.inl ())) gap +
        (Set.Iio (1 - (a : ℝ))).indicator
          (fun gap => resumeIntegral rate (fun pair => F (Sum.inr pair)) (mark a gap)) gap := by
    funext gap
    by_cases hg : 1 - (a : ℝ) ≤ gap
    · simp [sourceStep, hg, not_lt_of_ge hg]
    · have hb : gap < 1 - (a : ℝ) := lt_of_not_ge hg
      simp [sourceStep, hg, hb]
  rw [hSplit, lintegral_add_left (measurable_const.indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, lintegral_indicator measurableSet_Iio,
    lintegral_const, Measure.restrict_apply_univ,
    exponential_survival (show (0 : ℝ) < rate from hr) _ (sub_nonneg.mpr a.property.2),
    arrival_integral hr a (fun pair => F (Sum.inr pair)) (hF.comp measurable_inr)]
  rw [mul_comm (F (Sum.inl ()))]
  rfl

/-- Full first-event law agreement: an actual external exponential gap,
with the remaining-pattern law attached on the arrival branch, equals
the chronological first event of the remaining Poisson/uniform cloud. -/
theorem source_cloud_agreement {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval) (ha : a < 1)
    (F : Event → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, sourceStep rate a F gap ∂expMeasure (rate : ℝ)) =
      ∫⁻ sample, F (firstEvent sample) ∂cloudLaw rate a := by
  rw [source_event_kernel hr a F hF, first_event_kernel rate a ha F hF]

end ButterflyQueues.LCFSServiceKernel
