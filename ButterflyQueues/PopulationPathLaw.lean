module
public import ButterflyQueues.LCFSBoundaryStateLaw
public import ButterflyQueues.FifoPrefixAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PopulationPathLaw
open Butterfly ButterflyDecomposition TailCoupling
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

def counts (path : ℝ → Fin d → Address d → Bool → ENNReal) :=
  fun t s v port => FifoPopulationAccounting.countOfWork (path t s v port)

theorem measurable_counts : Measurable (@counts d) := by
  exact measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun s =>
    measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun port =>
      FifoPopulationAccounting.measurable_countOfWork.comp
        ((measurable_pi_apply port).comp ((measurable_pi_apply v).comp
          ((measurable_pi_apply s).comp (measurable_pi_apply t))))))))

theorem measurable_right (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) :
    Measurable (AdaptiveQueueStateLaw.trajectory first second external true) := by
  let ref (source : Ω) := ((external source).2, (external source).2)
  have hRef : Measurable ref := (measurable_snd.comp hExternal).prodMk (measurable_snd.comp hExternal)
  have hEq : AdaptiveQueueStateLaw.trajectory first second external true =
      AdaptiveQueueStateLaw.trajectory second second ref false ∘
        NestedRoutingCoordinates.flatTransform (AdaptiveNetworkRouting.offset first second external) d := by
    funext pair t
    rw [← AdaptiveQueueStateLaw.history_trajectory]
    change AdaptiveQueueStateLaw.state first second external true t d
        ((NestedRoutingCoordinates.flatten Ω (Address d) d).symm pair) =
      AdaptiveQueueStateLaw.trajectory second second ref false
        (NestedRoutingCoordinates.flatTransform (AdaptiveNetworkRouting.offset first second external) d pair) t
    rw [← AdaptiveQueueStateLaw.history_trajectory]
    unfold NestedRoutingCoordinates.flatTransform
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    exact (AdaptiveQueueStateLaw.state_transform first second external t d _).symm
  rw [hEq]
  exact (AdaptiveQueueStateLaw.measurable_trajectory_left second ref hRef).comp
    (FlatNetworkRouting.routing_preserving μ p first second external hExternal).measurable

/-- The entire population observation of the aligned comparison path
has the original independent-Poisson FIFO law. Measurability is proved
from the routing conjugacy, rather than inferred from a pushforward. -/
theorem poisson_count_path_law (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)).map
        (counts ∘ AdaptiveQueueStateLaw.trajectory first second
          (LCFSBoundaryCoupling.componentInputs stage fixed rate p) true) =
      ((Measure.infinitePi (fun _ : Address (d - 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (d - 1) p)).map (counts ∘ LCFSBoundaryStateLaw.ordinary second) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  rw [← Measure.map_map measurable_counts
      (measurable_right (LCFSRoutedLayer.law (Address d) rate p) p first second _ (LCFSBoundaryRouting.measurable_external stage fixed rate p)),
    LCFSBoundaryStateLaw.poisson_right_path_law stage fixed hr p hLoad first second,
    Measure.map_map measurable_counts (LCFSBoundaryStateLaw.measurable_ordinary second)]

theorem eventual_count_path_agreement (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → InitialLayer (d - 1)) :
    ∀ᵐ pair ∂(LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      ∀ᶠ t : ℝ in atTop,
        counts (AdaptiveQueueStateLaw.trajectory first second
          (LCFSBoundaryCoupling.componentInputs stage fixed rate p) false pair) t =
        counts (AdaptiveQueueStateLaw.trajectory first second
          (LCFSBoundaryCoupling.componentInputs stage fixed rate p) true pair) t := by
  filter_upwards [LCFSBoundaryStateLaw.eventual_path_agreement stage fixed hr p hp hp' hLoad first second]
    with pair hPair
  filter_upwards [hPair] with t ht
  exact congrArg (fun state => fun s v port => FifoPopulationAccounting.countOfWork (state s v port)) ht
end ButterflyQueues.PopulationPathLaw
