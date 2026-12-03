module
public import ButterflyQueues.StationarySources
public import ButterflyQueues.StationaryRouting
public import Mathlib.MeasureTheory.Function.Floor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ButterflyQueues.StationarySourceRouting

/-- Signed source-event count between the old origin and the new one.
For finite integer-valued point counts, the floors are exact. On arbitrary
measures this is a measurable total function; the clock-label identification
is a separate property of regular point configurations. -/
noncomputable def clock (points : Measure ℝ) (h : ℝ) : ℤ :=
  ⌊(points (Set.Ioc 0 h)).toReal⌋ - ⌊(points (Set.Ioc h 0)).toReal⌋

theorem measurable_clock (h : ℝ) : Measurable (fun points => clock points h) := by
  exact ((Measure.measurable_coe (measurableSet_Ioc (a := 0) (b := h))).ennreal_toReal.floor).sub
    ((Measure.measurable_coe (measurableSet_Ioc (a := h) (b := 0))).ennreal_toReal.floor)

@[simp] theorem clock_zero (points : Measure ℝ) : clock points 0 = 0 := by simp [clock]

noncomputable def law (ι : Type*) (rate : ℝ≥0) (p : unitInterval) :
    Measure ((ι → Measure ℝ) × (ι → ℤ → Bool)) :=
  (StationarySources.law ι rate).prod (QueueInput.routingInputLaw ι p)

theorem probability (ι : Type*) (rate : ℝ≥0) (p : unitInterval) :
    IsProbabilityMeasure (law ι rate p) := by
  have := StationarySources.probability ι rate
  unfold law
  infer_instance

noncomputable def moveOrigin {ι : Type*} (h : ℝ)
    (sample : (ι → Measure ℝ) × (ι → ℤ → Bool)) :
    (ι → Measure ℝ) × (ι → ℤ → Bool) :=
  (StationarySources.moveOrigin h sample.1,
    StationaryRouting.shiftFamily sample.2 (fun i => clock (sample.1 i) h))

/-- The first-level source and routing law is preserved when the observation
origin changes and the fresh routing marks are shifted by source counts.
Instantiating `ι` with butterfly addresses gives its source layer. -/
theorem moveOrigin_preserving (ι : Type*) (rate : ℝ≥0) (p : unitInterval) (h : ℝ) :
    MeasurePreserving (moveOrigin (ι := ι) h) (law ι rate p) (law ι rate p) := by
  have := StationarySources.probability ι rate
  exact StationaryRouting.skew_preserving p (StationarySources.moveOrigin h)
    (StationarySources.moveOrigin_preserving ι rate h)
    (fun sources i => clock (sources i) h)
    (fun i => (measurable_clock h).comp (measurable_pi_apply i))

end ButterflyQueues.StationarySourceRouting
