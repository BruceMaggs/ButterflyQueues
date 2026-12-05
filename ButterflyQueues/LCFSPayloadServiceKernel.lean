module
public import ButterflyQueues.PoissonPayloadRemaining
public import ButterflyQueues.LCFSArrivalClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSPayloadServiceKernel
open PoissonPattern PoissonPayloadKernel LCFSArrivalClock
variable {P : Type*} [MeasurableSpace P] [Inhabited P]
local instance : Inhabited unitInterval := ⟨0⟩

def payloadIntegral (rate : ℝ≥0) (ν : Measure P)
    (F : Mark P × List (Mark P) → ℝ≥0∞) (time : unitInterval) : ℝ≥0∞ :=
  ∫⁻ payload, resumeIntegral rate ν F (time, payload) ∂ν

theorem measurable_payloadIntegral (rate : ℝ≥0) (ν : Measure P) [IsProbabilityMeasure ν]
    {F : Mark P × List (Mark P) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (payloadIntegral rate ν F) :=
  (measurable_resumeIntegral rate ν hF).lintegral_prod_right'

/-- External exponential preemption, including an independent payload and
the entire remaining marked pattern, agrees with the Poisson first event. -/
theorem arrival_integral {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval)
    (ν : Measure P) [IsProbabilityMeasure ν]
    (F : Mark P × List (Mark P) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, payloadIntegral rate ν F (mark a gap)
      ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ)))) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (x, list) ∂law rate (PoissonPayloadRemaining.remaining x.1 ν)
            ∂PoissonPayloadRemaining.remaining a ν := by
  have hH := measurable_payloadIntegral rate ν hF
  have hClock : (∫⁻ gap, payloadIntegral rate ν F (mark a gap)
      ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ)))) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ time : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((time : ℝ) - (a : ℝ)))) *
          payloadIntegral rate ν F time ∂PoissonRemainingKernel.remaining a := by
    calc
      _ = ∫⁻ time, payloadIntegral rate ν F time
          ∂((expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ)))).map (mark a) :=
        (lintegral_map hH (measurable_mark a)).symm
      _ = ∫⁻ time, payloadIntegral rate ν F time ∂(PoissonRemainingKernel.remaining a).withDensity
          (fun time => density (rate : ℝ) (a : ℝ) (time : ℝ)) := by
        rw [arrival_mark_law (show (0 : ℝ) < rate from hr)]
      _ = ∫⁻ time, density (rate : ℝ) (a : ℝ) (time : ℝ) * payloadIntegral rate ν F time
          ∂PoissonRemainingKernel.remaining a :=
        lintegral_withDensity_eq_lintegral_mul _
          ((measurable_density _ _).comp measurable_subtypeVal) hH
      _ = _ := by
        have hd (time : unitInterval) : density (rate : ℝ) (a : ℝ) (time : ℝ) =
            ENNReal.ofReal (rate : ℝ) *
              ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((time : ℝ) - (a : ℝ)))) :=
          ENNReal.ofReal_mul rate.property
        simp_rw [hd, mul_assoc]
        exact lintegral_const_mul' _ _ (by simp)
  rw [hClock]
  have hFactor : Measurable (fun x : Mark P =>
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ))))) :=
    (((measurable_subtypeVal.comp measurable_fst).sub_const (a : ℝ)).const_mul
      (-(rate : ℝ))).exp.ennreal_ofReal
  have hm : Measurable (fun x : Mark P =>
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) * resumeIntegral rate ν F x) :=
    hFactor.mul (measurable_resumeIntegral rate ν hF)
  change _ = ENNReal.ofReal (rate : ℝ) * ∫⁻ x : Mark P,
    ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
      resumeIntegral rate ν F x ∂(PoissonRemainingKernel.remaining a).prod ν
  rw [lintegral_prod _ hm.aemeasurable]
  congr 1
  apply lintegral_congr
  intro time
  change ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((time : ℝ) - (a : ℝ)))) *
    (∫⁻ payload, resumeIntegral rate ν F (time, payload) ∂ν) = _
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

def sourceStep (rate : ℝ≥0) (a : unitInterval) (ν : Measure P)
    (F : PoissonPayloadRemaining.Event P → ℝ≥0∞) (gap : ℝ) : ℝ≥0∞ :=
  if 1 - (a : ℝ) ≤ gap then F (Sum.inl ())
  else payloadIntegral rate ν (fun pair => F (Sum.inr pair)) (mark a gap)

theorem measurable_sourceStep (rate : ℝ≥0) (a : unitInterval) (ν : Measure P) [IsProbabilityMeasure ν]
    {F : PoissonPayloadRemaining.Event P → ℝ≥0∞} (hF : Measurable F) :
    Measurable (sourceStep rate a ν F) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    ((measurable_payloadIntegral rate ν (hF.comp measurable_inr)).comp (measurable_mark a))

theorem source_event_kernel {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval)
    (ν : Measure P) [IsProbabilityMeasure ν]
    (F : PoissonPayloadRemaining.Event P → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, sourceStep rate a ν F gap ∂expMeasure (rate : ℝ)) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F (Sum.inl ()) +
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (Sum.inr (x, list)) ∂law rate (PoissonPayloadRemaining.remaining x.1 ν)
            ∂PoissonPayloadRemaining.remaining a ν := by
  have hSplit : sourceStep rate a ν F = fun gap : ℝ =>
      (Set.Ici (1 - (a : ℝ))).indicator (fun _ => F (Sum.inl ())) gap +
        (Set.Iio (1 - (a : ℝ))).indicator
          (fun gap => payloadIntegral rate ν (fun pair => F (Sum.inr pair)) (mark a gap)) gap := by
    funext gap
    by_cases hg : 1 - (a : ℝ) ≤ gap
    · simp [sourceStep, hg, not_lt_of_ge hg]
    · have hb : gap < 1 - (a : ℝ) := lt_of_not_ge hg
      simp [sourceStep, hg, hb]
  rw [hSplit, lintegral_add_left (measurable_const.indicator measurableSet_Ici),
    lintegral_indicator measurableSet_Ici, lintegral_const, Measure.restrict_apply_univ,
    PoissonRemainingKernel.exponential_survival (show (0 : ℝ) < rate from hr)
      _ (sub_nonneg.mpr a.property.2)]
  rw [lintegral_indicator measurableSet_Iio,
    arrival_integral hr a ν (fun pair => F (Sum.inr pair)) (hF.comp measurable_inr),
    mul_comm (F (Sum.inl ()))]

/-- Full marked source/cloud first-event agreement. This is a kernel
identity; identifying all chronological parent interruptions requires
composing it with the already proved concrete stopped-child recursion. -/
theorem source_cloud_agreement {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval) (ha : a < 1)
    (ν : Measure P) [IsProbabilityMeasure ν]
    (F : PoissonPayloadRemaining.Event P → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, sourceStep rate a ν F gap ∂expMeasure (rate : ℝ)) =
      ∫⁻ sample, F (PoissonPayloadRemaining.firstEvent sample)
        ∂PoissonPayloadRemaining.cloudLaw rate a ν := by
  rw [source_event_kernel hr a ν F hF, PoissonPayloadRemaining.first_event_kernel rate a ha ν F hF]

end ButterflyQueues.LCFSPayloadServiceKernel
