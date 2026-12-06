module
public import ButterflyQueues.BypassFiniteStationaryProperties
public import ButterflyQueues.NativePoissonFuture
public import ButterflyQueues.PoissonFutureRate
public import ButterflyQueues.BoundedCouplingExpectations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace ButterflyQueues.PoissonClockFlow
theorem positive_average {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ sample ∂law rate, Tendsto (fun n : ℕ =>
      RoutedQueueRestriction.positive (stream sample.val sample.property) n / (n : ℝ))
      atTop (𝓝 (rate : ℝ)⁻¹) := by
  have hEq := (FullMeasureSubtype.inclusion_preserving measurableSet_good (ae_good hr)).quasiMeasurePreserving.ae
    (NativePoissonFuture.ae_future_eq hr)
  have hMean := (points_preserving hr).quasiMeasurePreserving.ae (PoissonFutureRate.ae_average hr)
  filter_upwards [hEq, hMean] with sample he hm
  change Tendsto (fun n : ℕ => NativePoissonFuture.future sample.val n / (n : ℝ)) _ _
  rw [he]
  exact hm
end ButterflyQueues.PoissonClockFlow

namespace ButterflyQueues.BypassFiniteStationaryCoupling
open Butterfly TailCoupling JointStationaryNetwork RoutedPoissonSourceLaw
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem source_matches (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    Matches (source (BypassPoissonBoundary.layer d hr hp hp')) := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (PoissonClockFlow.law (portRate rate p index.2)) :=
    fun index => PoissonClockFlow.law_probability (BypassPoissonBoundary.port_positive hr hp hp' index.2)
  have hRates : ∀ᵐ sample ∂BypassPoissonBoundary.law d rate p, ∀ index : Address d × Bool,
      Tendsto (fun n : ℕ => RoutedQueueRestriction.positive
        (PoissonClockFlow.stream (sample index).val (sample index).property) n / (n : ℝ))
        atTop (𝓝 (portRate rate p index.2 : ℝ)⁻¹) := by
    rw [ae_all_iff]
    intro index
    exact (measurePreserving_eval_infinitePi
      (fun index : Address d × Bool => PoissonClockFlow.law (portRate rate p index.2)) index).quasiMeasurePreserving.ae
        (PoissonClockFlow.positive_average (BypassPoissonBoundary.port_positive hr hp hp' index.2))
  filter_upwards [hRates] with sample hs
  refine ⟨fun _ _ => equivalent_refl _, ?_, Eventually.of_forall (fun _ => rfl)⟩
  intro v port
  have he : (portRate rate p port : ℝ) = (rate : ℝ) * QueueInput.portProbability p port :=
    PoissonColourCounts.routing_rate _ _ _
  change Tendsto (fun n : ℕ => RoutedQueueRestriction.positive
    (PoissonClockFlow.stream (sample (v, port)).val (sample (v, port)).property) n / (n : ℝ)) _ _
  simpa only [he, mul_inv_rev, mul_comm] using hs (v, port)

def allSteps (d : ℕ) (initial : Fin d → InitialLayer d) : List (Fin d × InitialLayer d) :=
  List.ofFn (fun stage : Fin d => (BypassPoissonBoundary.incomingStage stage, initial stage))

def network (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (initial : Fin d → InitialLayer d) : Construction d rate p :=
  iterate hr hp hp' hLoad (allSteps d initial) (source (BypassPoissonBoundary.layer d hr hp hp'))

theorem network_reference (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (initial : Fin d → InitialLayer d) :
    (network d hr hp hp' hLoad initial).reference = BypassPoissonBoundary.model d hr hp hp' hLoad := by
  rw [network, iterate_reference]
  simp only [allSteps, List.map_ofFn]
  rfl

/-- An actual finite-start mixed FIFO butterfly couples with the jointly
stationary process, while preserving the full independent routing law. -/
theorem network_matches (d : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (initial : Fin d → InitialLayer d) :
    Matches (network d hr hp hp' hLoad initial) :=
  iterate_matches hr hp hp' hLoad _ _ (source_matches d hr hp hp')

theorem observation_limit (M : Construction d rate p) (hMatch : Matches M)
    (φ : JointStationaryNetwork.History d → ℝ) (hφ : Measurable φ) (K : ℝ)
    (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n : ℕ => ∫ data, φ (M.state (n : ℝ) data) ∂M.noiseLaw) atTop
      (𝓝 (∫ sample, φ (M.reference.state 0 sample) ∂M.reference.base.measure)) := by
  have hStateMeas (t : ℝ) : Measurable (M.state t) :=
    measurable_pi_iff.mpr (fun level => measurable_pi_iff.mpr (fun q => M.measurable_state t level q))
  have hs (n : ℕ) : IdentDistrib (fun sample => M.reference.state (n : ℝ) (M.projection sample))
      (M.reference.state 0) M.measure M.reference.base.measure := by
    refine ⟨((JointStationaryNetwork.measurable_state M.reference _).comp M.projection_preserving.measurable).aemeasurable,
      (JointStationaryNetwork.measurable_state M.reference 0).aemeasurable, ?_⟩
    change M.measure.map (M.reference.state (n : ℝ) ∘ M.projection) = _
    rw [← Measure.map_map (JointStationaryNetwork.measurable_state M.reference _) M.projection_preserving.measurable,
      M.projection_preserving.map_eq]
    exact (JointStationaryNetwork.state_identDistrib M.reference (n : ℝ)).map_eq
  have hEq : ∀ᵐ sample ∂M.measure, ∀ᶠ n : ℕ in atTop,
      M.state (n : ℝ) (M.noise sample) = M.reference.state (n : ℝ) (M.projection sample) := by
    filter_upwards [hMatch] with sample hm
    exact (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hm.2.2
  have hLim := BoundedCouplingExpectations.observation_tendsto M.measure M.reference.base.measure
    (fun n sample => M.state (n : ℝ) (M.noise sample))
    (fun n sample => M.reference.state (n : ℝ) (M.projection sample)) (M.reference.state 0)
    (fun n => (hStateMeas _).comp M.noise_preserving.measurable) hs hEq φ hφ K hBound
  have hIntegral (n : ℕ) := M.noise_preserving.hasLaw.integral_comp
    ((hφ.comp (hStateMeas (n : ℝ))).aestronglyMeasurable)
  apply hLim.congr'
  exact Eventually.of_forall (fun n => hIntegral n)

end ButterflyQueues.BypassFiniteStationaryCoupling
