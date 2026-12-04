module
public import ButterflyQueues.RegularRoutedOutput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace ButterflyQueues.StationaryLayerClosure
open Butterfly StationaryButterflyStep

/-- A stationary layer with regular indexed outputs and the rate invariant
needed to derive the stability of the next layer. -/
structure Layer (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) where
  Sample : Type u
  [measurableSpace : MeasurableSpace Sample]
  measure : Measure Sample
  probability : IsProbabilityMeasure measure
  input : Input dimension Sample measure
  rates : ∀ᵐ ω ∂measure, OutputRates input rate p ω

attribute [instance] Layer.measurableSpace Layer.probability

variable {dimension : ℕ} {rate : ℝ≥0} {p : unitInterval}

/-- Extend a supplied stationary layer. No downstream stationary law or
negative-drift premise is assumed: both are constructed from the rate invariant. -/
noncomputable def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (layer : Layer dimension rate p) (stage : Fin dimension) : Layer dimension rate p := by
  have hFull := ae_good layer.input stage hr p hp hp' hLoad layer.rates
  exact
    { Sample := GoodSample layer.input stage
      measurableSpace := inferInstance
      measure := goodLaw layer.input stage p
      probability := goodLaw_probability layer.input stage p hFull
      input := regularOutputInput layer.input stage p hFull
      rates := regularOutputInput_rates layer.input stage hr p hp hp' hLoad layer.rates hFull }

/-- The nested sample space retains the upstream trajectory and adds fresh
routing marks. Iterate an increasing stage prefix for a butterfly. -/
noncomputable def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    List (Fin dimension) → Layer dimension rate p → Layer dimension rate p
  | [], layer => layer
  | stage :: stages, layer => iterate hr hp hp' hLoad stages (next hr hp hp' hLoad layer stage)

noncomputable def nextProjection (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (layer : Layer dimension rate p) (stage : Fin dimension) :
    (next hr hp hp' hLoad layer stage).Sample → layer.Sample := fun pair => pair.val.1

theorem nextProjection_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (layer : Layer dimension rate p) (stage : Fin dimension) :
    MeasurePreserving (nextProjection hr hp hp' hLoad layer stage)
      (next hr hp hp' hLoad layer stage).measure layer.measure := by
  have hFull := ae_good layer.input stage hr p hp hp' hLoad layer.rates
  have hInclusion := FullMeasureSubtype.inclusion_preserving
    (measurableSet_good layer.input stage) hFull
  exact (measurePreserving_fst (μ := layer.measure)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).comp hInclusion

theorem nextProjection_timeShift (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (layer : Layer dimension rate p) (stage : Fin dimension) (h : ℝ)
    (sample : (next hr hp hp' hLoad layer stage).Sample) :
    nextProjection hr hp hp' hLoad layer stage
      ((next hr hp hp' hLoad layer stage).input.timeShift h sample) =
        layer.input.timeShift h (nextProjection hr hp hp' hLoad layer stage sample) := rfl

abbrev Configuration (dimension : ℕ) := Address dimension → Bool → Measure ℝ

noncomputable def outputs (layer : Layer dimension rate p) (ω : layer.Sample) :
    Configuration dimension := fun address port =>
  TwoSidedMerge.countingMeasure (layer.input.output ω address port)

theorem measurable_outputs (layer : Layer dimension rate p) : Measurable (outputs layer) :=
  measurable_pi_iff.mpr (fun address => measurable_pi_iff.mpr (fun port =>
    TwoSidedMerge.measurable_countingMeasure _ (layer.input.measurable_time address port)))

noncomputable def translate (h : ℝ) (configuration : Configuration dimension) :
    Configuration dimension := fun address port =>
  (configuration address port).map (fun t => t + h)

theorem measurable_translate (h : ℝ) : Measurable (@translate dimension h) := by
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  exact measurable_pi_iff.mpr (fun address => measurable_pi_iff.mpr (fun port =>
    (Measure.measurable_map _ hMap).comp
      ((measurable_pi_apply port).comp (measurable_pi_apply address))))

theorem outputs_covariance (layer : Layer dimension rate p) (h : ℝ) (ω : layer.Sample) :
    outputs layer (layer.input.timeShift h ω) = translate h (outputs layer ω) := by
  funext address port
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  change Measure.sum (fun i => Measure.dirac
    ((layer.input.output (layer.input.timeShift h ω) address port).time i)) = _
  change _ = (Measure.sum (fun i => Measure.dirac
    ((layer.input.output ω address port).time i))).map (fun t => t + h)
  rw [Measure.map_sum hMap.aemeasurable]
  simp only [Measure.map_dirac' hMap]
  trans Measure.sum (fun i => Measure.dirac
    ((layer.input.output ω address port).time (i + layer.input.offset h ω address port) + h))
  · apply congrArg Measure.sum
    funext i
    rw [layer.input.covariance]
  · exact Measure.sum_comp_equiv (relabel (layer.input.offset h ω address port))
      (fun i => Measure.dirac ((layer.input.output ω address port).time i + h))

noncomputable def outputLaw (layer : Layer dimension rate p) : Measure (Configuration dimension) :=
  layer.measure.map (outputs layer)

theorem outputLaw_probability (layer : Layer dimension rate p) :
    IsProbabilityMeasure (outputLaw layer) := by unfold outputLaw; infer_instance

theorem outputLaw_stationary (layer : Layer dimension rate p) (h : ℝ) :
    (outputLaw layer).map (translate h) = outputLaw layer := by
  unfold outputLaw
  rw [Measure.map_map (measurable_translate h) (measurable_outputs layer)]
  have hFunction : translate h ∘ outputs layer = outputs layer ∘ layer.input.timeShift h :=
    funext (fun ω => (outputs_covariance layer h ω).symm)
  rw [hFunction, ← Measure.map_map (measurable_outputs layer) (layer.input.preserving h).measurable,
    (layer.input.preserving h).map_eq]

section Joint
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
  (layer : Layer dimension rate p) (stage : Fin dimension)

noncomputable def jointOutputs (sample : (next hr hp hp' hLoad layer stage).Sample) :
    Configuration dimension × Configuration dimension :=
  (outputs layer (nextProjection hr hp hp' hLoad layer stage sample),
    outputs (next hr hp hp' hLoad layer stage) sample)

theorem measurable_jointOutputs : Measurable (jointOutputs hr hp hp' hLoad layer stage) :=
  ((measurable_outputs layer).comp
    (nextProjection_preserving hr hp hp' hLoad layer stage).measurable).prodMk
      (measurable_outputs (next hr hp hp' hLoad layer stage))

theorem jointOutputs_covariance (h : ℝ)
    (sample : (next hr hp hp' hLoad layer stage).Sample) :
    jointOutputs hr hp hp' hLoad layer stage
      ((next hr hp hp' hLoad layer stage).input.timeShift h sample) =
        Prod.map (translate h) (translate h) (jointOutputs hr hp hp' hLoad layer stage sample) := by
  apply Prod.ext
  · change outputs layer (nextProjection hr hp hp' hLoad layer stage
      ((next hr hp hp' hLoad layer stage).input.timeShift h sample)) = _
    rw [nextProjection_timeShift, outputs_covariance]
    rfl
  · exact outputs_covariance (next hr hp hp' hLoad layer stage) h sample

noncomputable def jointLaw : Measure (Configuration dimension × Configuration dimension) :=
  (next hr hp hp' hLoad layer stage).measure.map (jointOutputs hr hp hp' hLoad layer stage)

/-- The old and new output processes are stationary jointly under the same
real-time shift; marginal stationarity alone is not used as a substitute. -/
theorem jointLaw_stationary (h : ℝ) :
    (jointLaw hr hp hp' hLoad layer stage).map (Prod.map (translate h) (translate h)) =
      jointLaw hr hp hp' hLoad layer stage := by
  have hMeas := (measurable_translate (dimension := dimension) h).prodMap
    (measurable_translate (dimension := dimension) h)
  unfold jointLaw
  rw [Measure.map_map hMeas (measurable_jointOutputs hr hp hp' hLoad layer stage)]
  have hFunction : Prod.map (translate h) (translate h) ∘ jointOutputs hr hp hp' hLoad layer stage =
      jointOutputs hr hp hp' hLoad layer stage ∘
        (next hr hp hp' hLoad layer stage).input.timeShift h :=
    funext (fun sample => (jointOutputs_covariance hr hp hp' hLoad layer stage h sample).symm)
  rw [hFunction, ← Measure.map_map (measurable_jointOutputs hr hp hp' hLoad layer stage)
    ((next hr hp hp' hLoad layer stage).input.preserving h).measurable,
    ((next hr hp hp' hLoad layer stage).input.preserving h).map_eq]

end Joint
end ButterflyQueues.StationaryLayerClosure
