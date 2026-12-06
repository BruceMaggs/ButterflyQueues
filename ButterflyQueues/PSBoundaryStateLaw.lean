module
public import ButterflyQueues.AdaptiveQueueStateLaw
public import ButterflyQueues.PSBoundaryRouting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSBoundaryStateLaw
open Butterfly ButterflyDecomposition TailCoupling
variable {d : ℕ}

def ordinary {k : ℕ} (initial : Fin k → InitialLayer k) :=
  AdaptiveQueueStateLaw.trajectory initial initial (fun inputs : Inputs k => (inputs, inputs)) false

theorem measurable_ordinary {k : ℕ} (initial : Fin k → InitialLayer k) : Measurable (ordinary initial) :=
  AdaptiveQueueStateLaw.measurable_trajectory_left initial _ (measurable_id.prodMk measurable_id)

/-- The entire actual right-hand queue-workload path, on the original
finite routing-array space, has the ordinary FIFO path law. -/
theorem right_path_law (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)).map
        (AdaptiveQueueStateLaw.trajectory first second
          (PSBoundaryCoupling.componentInputs stage fixed rate p) true) =
      ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)).map
        (fun pair => ordinary second (PSBoundaryRouting.reference stage fixed rate p pair.1, pair.2)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  exact AdaptiveQueueStateLaw.trajectory_law _ p first second _
    (PSBoundaryRouting.measurable_external stage fixed rate p)

/-- The comparison path is a genuine ordinary FIFO butterfly fed by
independent Poisson future streams and independent original routing.
No queue-state law identification remains as an application premise. -/
theorem poisson_right_path_law (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)).map
        (AdaptiveQueueStateLaw.trajectory first second
          (PSBoundaryCoupling.componentInputs stage fixed rate p) true) =
      ((Measure.infinitePi (fun _ : Address (d - 1) => PSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (d - 1) p)).map (ordinary second) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  have hMap := (PSBoundaryRouting.reference_preserving stage fixed hr p hLoad).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (d - 1) p))
  rw [right_path_law stage fixed hr p hLoad first second, ← hMap.map_eq,
    Measure.map_map (measurable_ordinary second) hMap.measurable]
  rfl

/-- The physical workload coupling and the identified Poisson/FIFO
comparison law hold on the same original probability space. -/
theorem eventual_path_agreement (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    ∀ᵐ pair ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      ∀ᶠ t : ℝ in atTop,
        AdaptiveQueueStateLaw.trajectory first second
            (PSBoundaryCoupling.componentInputs stage fixed rate p) false pair t =
          AdaptiveQueueStateLaw.trajectory first second
            (PSBoundaryCoupling.componentInputs stage fixed rate p) true pair t := by
  filter_upwards [PSBoundaryCoupling.ae_network_workload stage fixed hr p hp hp' hLoad first second]
    with pair hp
  filter_upwards [hp] with t ht
  funext s v port
  exact ht (s, (v, port))
end ButterflyQueues.PSBoundaryStateLaw
