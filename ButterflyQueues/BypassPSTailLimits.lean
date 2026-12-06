module
public import ButterflyQueues.BypassDrivenFifoHistory
public import ButterflyQueues.BypassPSPortRewire
public import ButterflyQueues.BypassPhysicalObservations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassPSTailLimits
open Butterfly TailCoupling BypassPoissonFifoLimits
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem measurable_late : Measurable (@BypassFirstPopulationConversion.late d) := by
  exact measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    measurable_merge _ _ (BypassPSBoundaryCoupling.measurable_finiteOutput v false)
      (BypassPSBoundaryCoupling.measurable_finiteOutput v true) n))

theorem measurable_early : Measurable (@BypassFirstPopulationConversion.early d) := by
  exact measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    measurable_merge _ _ (BypassPSBoundaryCoupling.measurable_finiteOutput v false)
      (FifoInitialState.measurable_departure _ (fun _ => 0)
        (fun j => (PoissonFutureStream.measurable_stream j).comp
          (LCFSCycles.measurable_arrivalProcess.comp (measurable_pi_apply (v, true)))) measurable_const) n))

theorem routing_infinite (d : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᵐ marks ∂RatedButterfly.routingLaw d p,
      ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite := by
  rw [ae_all_iff]
  intro s
  have hh := (measurePreserving_eval_infinitePi
    (fun _ : Fin d => QueueInput.routingInputLaw (Address d) p) s).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address d) p)
  filter_upwards [hh] with marks hm
  intro v port
  exact routing_infinite_of_density _ _
    (FirstLevelDepartureStreams.port_positive p hp hp' port) ((hm v).2.1 port)

def stationaryTest (M : JointStationaryNetwork.StatefulLayer d rate p) (φ : Cube d → ℝ) : ℝ :=
  ∫ sample, φ (view (M.state 0 sample)) ∂M.base.measure

/-- The PS-fed FIFO tail has the ordinary stationary FIFO limit on the
same number of rows. Its driving data are the PS sample's actual output
streams, with only a measure-preserving port permutation. -/
theorem observation_limit (k : ℕ) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (φ : Cube (k + 1) → ℝ) (hφ : Measurable φ) (K : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n : ℕ => ∫ pair,
      φ (BypassOrdinaryHistory.ordinary (BypassFirstPopulationConversion.late pair.1, pair.2) (n : ℝ))
      ∂(BypassPSLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw (k + 1) p)) atTop
      (𝓝 (stationaryTest (BypassNativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference φ)) := by
  let boundary := BypassPSBoundaryCoupling.source (d := k + 1) hr hp hp' hLoad
  let stage := BypassPoissonBoundary.incomingStage (⟨0, by omega⟩ : Fin (k + 1))
  have hLim := BypassDrivenFifoHistory.observation_limit
    (hr := hr) (hp := hp) (hp' := hp') (hLoad := hLoad) (k := k)
    (boundary := boundary) boundary rfl
    (BypassPSBoundaryCoupling.source_matches hr hp hp' hLoad) φ hφ K hBound
  have href := BypassDrivenFifoHistory.reference_eq boundary hr hp hp' hLoad rfl k (by omega)
  change Tendsto _ atTop (𝓝 (stationaryTest
    (BypassDrivenFifoHistory.model boundary hr hp hp' hLoad k (by omega)).reference φ)) at hLim
  rw [href] at hLim
  have hpPS := BypassPSLayer.law_probability (Address (k + 1)) rate p hLoad
  have hMap := (BypassPSPortRewire.preserving stage rate p hLoad).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (k + 1) p))
  have hExt : Measurable (BypassDrivenFifoHistory.external boundary (by omega : 0 < k + 1)) :=
    measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
      BypassFiniteStationaryCoupling.measurable_nextInput boundary stage v n))
  apply hLim.congr'
  apply Eventually.of_forall
  intro n
  have hm : Measurable (fun pair : BypassPSLayer.Sample (Address (k + 1)) ×
      (Fin (k + 1) → Marks (k + 1)) => φ (BypassOrdinaryHistory.ordinary
        (BypassDrivenFifoHistory.external boundary (by omega) pair.1, pair.2) (n : ℝ))) :=
    hφ.comp ((measurable_pi_apply (n : ℝ)).comp
      (BypassOrdinaryHistory.measurable_ordinary.comp (hExt.prodMap measurable_id)))
  have hi := hMap.hasLaw.integral_comp hm.aestronglyMeasurable
  have he (sample : BypassPSLayer.Sample (Address (k + 1))) :
      BypassDrivenFifoHistory.external boundary (by omega)
        (BypassPSPortRewire.rewire stage sample) = BypassFirstPopulationConversion.late sample := by
    funext v
    exact BypassPSPortRewire.nextInput_eq hr hp hp' hLoad stage sample v
  change (∫ pair, φ (BypassOrdinaryHistory.ordinary
      (BypassDrivenFifoHistory.external boundary (by omega) (BypassPSPortRewire.rewire stage pair.1), pair.2)
      (n : ℝ)) ∂(BypassPSLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw (k + 1) p)) =
    ∫ pair, φ (BypassOrdinaryHistory.ordinary
      (BypassDrivenFifoHistory.external boundary (by omega) pair.1, pair.2) (n : ℝ))
      ∂(BypassPSLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw (k + 1) p) at hi
  simp_rw [he] at hi
  exact hi.symm

theorem clipped_population_limit (k : ℕ) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (n : ℕ) (hn : n ≤ k + 1) (cap : NNReal) :
    Tendsto (fun j : ℕ => ∫ pair,
      ClippedPopulation.clip cap (BypassPrefixAccounting.prefixPopulation
        (BypassFirstPopulationConversion.late pair.1) pair.2 (j : ℝ) n hn)
      ∂(BypassPSLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw (k + 1) p)) atTop
      (𝓝 (stationaryTest (BypassNativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference
        (ClippedPopulation.clip cap ∘ BypassPhysicalObservations.population n hn))) := by
  have hLim := observation_limit k hr hp hp' hLoad
    (ClippedPopulation.clip cap ∘ BypassPhysicalObservations.population n hn)
    ((ClippedPopulation.measurable_clip cap).comp (BypassPhysicalObservations.measurable_population n hn))
    cap (fun _ => ClippedPopulation.clip_bound cap _)
  have := BypassPSLayer.law_probability (Address (k + 1)) rate p hLoad
  have hMarks := (measurePreserving_snd (μ := BypassPSLayer.law (Address (k + 1)) rate p)).quasiMeasurePreserving.ae
    (routing_infinite (k + 1) p hp hp')
  apply hLim.congr'
  apply Eventually.of_forall
  intro j
  apply integral_congr_ae
  have hGood := (Measure.quasiMeasurePreserving_fst (μ := BypassPSLayer.law (Address (k + 1)) rate p)
    (ν := RatedButterfly.routingLaw (k + 1) p)).ae
    (BypassFirstPopulationConversion.ae_good (d := k + 1) hr p hp hp' hLoad (j : ℝ))
  filter_upwards [hGood, hMarks] with pair hg hm
  exact congrArg (ClippedPopulation.clip cap)
    (BypassPhysicalObservations.physical_prefix _ _
      (BypassFirstPopulationConversion.late_regular pair.1 (j : ℝ) hg) hm
      (j : ℝ) (Nat.cast_nonneg j) n hn).symm

end ButterflyQueues.BypassPSTailLimits
