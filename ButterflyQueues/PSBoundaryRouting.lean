module
public import ButterflyQueues.FlatNetworkRouting
public import ButterflyQueues.PSBoundaryCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ButterflyQueues.PSBoundaryRouting
open Butterfly ButterflyDecomposition TailCoupling
variable {d : ℕ}

theorem measurable_external (stage : Fin d) (fixed : Component d 1 (d - 1))
    (rate : NNReal) (p : unitInterval) :
    Measurable (PSBoundaryCoupling.componentInputs stage fixed rate p) :=
  (measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    PSBoundaryCoupling.measurable_finiteInputs stage (assemble fixed v) n))).prodMk
      (measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
        PSBoundaryCoupling.measurable_referenceInputs stage rate p (assemble fixed v) n)))

def routingTransform (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :=
  NestedRoutingCoordinates.flatTransform
    (AdaptiveNetworkRouting.offset first second (PSBoundaryCoupling.componentInputs stage fixed rate p)) (d - 1)

/-- The complete recursively aligned routing array of an actual
PS-fed component retains the original law jointly with all upstream sources. -/
theorem routing_preserving (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    MeasurePreserving (routingTransform stage fixed rate p first second)
      ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p))
      ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  exact FlatNetworkRouting.routing_preserving _ p first second _ (measurable_external stage fixed rate p)

def reference (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (sources : PSAuxiliaryLayer.Sample (Address d)) : Inputs (d - 1) :=
  (PSBoundaryCoupling.componentInputs stage fixed rate p sources).2

def futureLaw (rate : NNReal) : Measure (ℕ → ℝ) :=
  (EquilibriumExponential.sourceLaw rate).map PoissonFutureStream.stream

/-- Each smaller butterfly receives the original independent Poisson
future streams, derived from its actual merged PS output measures. -/
theorem reference_preserving (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (reference stage fixed rate p) (PSAuxiliaryLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address (d - 1) => futureLaw rate)) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hJoint : MeasurePreserving (PSPoissonMerges.arrivals stage rate p)
      (PSAuxiliaryLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) :=
    ⟨PSPoissonMerges.measurable_arrivals stage rate p,
      PSPoissonMerges.arrivals_joint_law stage rate p hLoad⟩
  have hBound : 1 + (d - 1) ≤ d := by have := stage.isLt; omega
  have hComponent := (ButterflyComponentLaws.source_law hBound fixed (EquilibriumExponential.sourceLaw rate)).comp hJoint
  have hStream : Measurable PoissonFutureStream.stream :=
    measurable_pi_iff.mpr PoissonFutureStream.measurable_stream
  have hMap : MeasurePreserving
      (fun points : Address (d - 1) → Measure ℝ => fun v => PoissonFutureStream.stream (points v))
      (Measure.infinitePi (fun _ : Address (d - 1) => EquilibriumExponential.sourceLaw rate))
      (Measure.infinitePi (fun _ : Address (d - 1) => futureLaw rate)) := by
    refine ⟨measurable_pi_iff.mpr (fun v => hStream.comp (measurable_pi_apply v)), ?_⟩
    exact Measure.infinitePi_map_pi _ (fun _ => hStream)
  exact hMap.comp hComponent

/-- The actual reference streams and the complete aligned routing
array jointly have the original independent Poisson/iid-routing law. -/
theorem reference_routing_preserving (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    MeasurePreserving
      (fun pair => (reference stage fixed rate p pair.1,
        (routingTransform stage fixed rate p first second pair).2))
      ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p))
      ((Measure.infinitePi (fun _ : Address (d - 1) => futureLaw rate)).prod
        (RatedButterfly.routingLaw (d - 1) p)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  have h := ((reference_preserving stage fixed hr p hLoad).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (d - 1) p))).comp
      (routing_preserving stage fixed hr p hLoad first second)
  convert h using 1
  funext pair
  apply Prod.ext
  · exact congrArg (reference stage fixed rate p)
      (FlatNetworkRouting.flatTransform_source _ (d - 1) pair).symm
  · rfl

/-- Law of the actual coupled FIFO tail, now on the original source
space and the original finite array of independent routing choices. -/
theorem right_inputs_law (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)).map
        (fun pair => (TailCoupling.network (d - 1) first second pair.2
          (PSBoundaryCoupling.componentInputs stage fixed rate p pair.1) (d - 1) le_rfl).2) =
      ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)).map
        (fun pair => (TailCoupling.network (d - 1) second second pair.2
          (reference stage fixed rate p pair.1, reference stage fixed rate p pair.1) (d - 1) le_rfl).1) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  exact FlatNetworkRouting.right_full_inputs_law _ p first second _ (measurable_external stage fixed rate p)
end ButterflyQueues.PSBoundaryRouting
