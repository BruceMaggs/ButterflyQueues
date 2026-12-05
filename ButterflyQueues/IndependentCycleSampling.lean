module
public import ButterflyQueues.LCFSSourceRegeneration
public import Mathlib.Probability.Independence.Integration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

namespace ButterflyQueues.IndependentCycleSampling
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Length biasing and choosing an observation phase leave every innovation
independent of the sampled roof unchanged in law. -/
theorem future_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (roof : Ω → ℝ) (hRoof : Measurable roof) (frequency : ℝ≥0)
    (hMass : (frequency : ℝ≥0∞) * (∫⁻ ω, ENNReal.ofReal (roof ω) ∂μ) = 1)
    (future : Ω → E) (hFuture : Measurable future) (hIndep : IndepFun roof future μ) :
    MeasurePreserving (fun pair : Ω × ℝ => future pair.1)
      (CycleReversal.law μ roof frequency) (μ.map future) := by
  classical
  refine ⟨hFuture.comp measurable_fst, ?_⟩
  ext events hEvents
  have hPre : MeasurableSet ((fun pair : Ω × ℝ => future pair.1) ⁻¹' events) :=
    hEvents.preimage (hFuture.comp measurable_fst)
  have hObs : Measurable (fun pair : Ω × ℝ => future pair.1) := hFuture.comp measurable_fst
  rw [Measure.map_apply hObs hEvents, CycleReversal.law,
    smul_apply, Measure.restrict_apply hPre, smul_eq_mul,
    Measure.prod_apply (hPre.inter (CycleReversal.measurableSet_interior roof hRoof))]
  have hFibre : (fun ω => volume (Prod.mk ω ⁻¹'
      (((fun pair : Ω × ℝ => future pair.1) ⁻¹' events) ∩ CycleReversal.interior roof))) =
      fun ω => ENNReal.ofReal (roof ω) * events.indicator (fun _ : E => (1 : ℝ≥0∞)) (future ω) := by
    funext ω
    have hSet : Prod.mk ω ⁻¹'
        (((fun pair : Ω × ℝ => future pair.1) ⁻¹' events) ∩ CycleReversal.interior roof) =
        if future ω ∈ events then Set.Ioo 0 (roof ω) else ∅ := by
      ext t
      by_cases h : future ω ∈ events <;> simp [Set.mem_preimage, CycleReversal.interior, h]
    rw [hSet]
    by_cases h : future ω ∈ events <;> simp [h, Real.volume_Ioo]
  rw [hFibre]
  have hi : IndepFun (fun ω => ENNReal.ofReal (roof ω))
      (fun ω => events.indicator (fun _ : E => (1 : ℝ≥0∞)) (future ω)) μ :=
    hIndep.comp ENNReal.measurable_ofReal (measurable_const.indicator hEvents)
  have hFact : (∫⁻ ω, ENNReal.ofReal (roof ω) *
      events.indicator (fun _ : E => (1 : ℝ≥0∞)) (future ω) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (roof ω) ∂μ) *
        (∫⁻ ω, events.indicator (fun _ : E => (1 : ℝ≥0∞)) (future ω) ∂μ) := by
    simpa only [Pi.mul_apply, Function.comp_apply] using
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (ENNReal.measurable_ofReal.comp hRoof)
        ((measurable_const.indicator hEvents).comp hFuture) hi
  rw [hFact, ← mul_assoc, hMass, one_mul]
  rw [Measure.map_apply hFuture hEvents]
  have hIndicator : (fun ω => events.indicator (fun _ : E => (1 : ℝ≥0∞)) (future ω)) =
      (future ⁻¹' events).indicator (fun _ : Ω => (1 : ℝ≥0∞)) := by
    funext ω
    simp only [Set.indicator_apply, Set.mem_preimage]
  rw [hIndicator, lintegral_indicator (hEvents.preimage hFuture)]
  simp

end ButterflyQueues.IndependentCycleSampling