module
public import ButterflyQueues.BypassExtendedSources
public import ButterflyQueues.BypassFirstStepDecomposition
public import ButterflyQueues.BypassFirstMeanComparison
public import ButterflyQueues.BypassPSPortRewire
public import ButterflyQueues.BypassWiredPhysicalObservations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassFirstObservationTransport
open Butterfly TailCoupling
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
abbrev Points (d : ℕ) := (Address d × Bool) → Measure ℝ

def rewire (stage : Fin d) (points : Points d) : Points d :=
  fun q => points (BypassPSPortRewire.index stage q)

theorem rewire_preserving (stage : Fin d) (rate : NNReal) (p : unitInterval) :
    MeasurePreserving (rewire stage) (Measure.infinitePi (fun q : Address d × Bool =>
      EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p q.2)))
      (Measure.infinitePi (fun q : Address d × Bool =>
        EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p q.2))) := by
  have : ∀ q : Address d × Bool, IsProbabilityMeasure
      (EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p q.2)) :=
    fun q => EquilibriumExponential.sourceLaw_probability _
  exact ⟨measurable_pi_iff.mpr (fun q => measurable_pi_apply (BypassPSPortRewire.index stage q)),
    Measure.map_infinitePi_infinitePi_of_inj (BypassPSPortRewire.index_involutive stage).injective⟩

def early (points : Points d) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (PoissonFutureStream.stream (points (v, false)))
    (FifoInitialState.departure (PoissonFutureStream.stream (points (v, true))) 0)

theorem measurable_early : Measurable (@early d) := by
  exact measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    measurable_merge _ _ (fun j => (PoissonFutureStream.measurable_stream j).comp (measurable_pi_apply (v, false)))
      (FifoInitialState.measurable_departure _ (fun _ => 0)
        (fun j => (PoissonFutureStream.measurable_stream j).comp (measurable_pi_apply (v, true))) measurable_const) n))

def observation (t : ℝ) (n : ℕ) (hn : n ≤ d) (pair : Points d × (Fin d → Marks d)) : ENNReal :=
  BypassFirstMeanComparison.portPopulation t pair.1 +
    BypassPrefixAccounting.prefixPopulation (early pair.1) pair.2 t n hn

theorem measurable_observation (t : ℝ) (n : ℕ) (hn : n ≤ d) : Measurable (observation t n hn) :=
  ((BypassFirstMeanComparison.measurable_portPopulation t).comp measurable_fst).add
    ((BypassOrdinaryHistory.measurable_prefix t n hn).comp
      ((measurable_early.comp measurable_fst).prodMk measurable_snd))

theorem portPopulation_rewire (stage : Fin d) (points : Points d) (t : ℝ) :
    BypassFirstMeanComparison.portPopulation t (rewire stage points) =
      BypassFirstMeanComparison.portPopulation t points := by
  let e : Address d ≃ Address d :=
    (show Function.Involutive (flipBit stage) from flipBit_involutive stage).toPerm
  exact Equiv.sum_comp e (fun v => FifoPopulationAccounting.population
    (PoissonFutureStream.stream (points (v, true))) t)

theorem decoded_arrival (μ : Measure ℝ) : LCFSFinitePopulation.arrival μ 1 = PoissonFutureStream.stream μ := by
  funext n
  simp only [LCFSFinitePopulation.arrival, PoissonFutureStream.stream, PoissonFutureStream.time]
  rw [add_comm (1 : ℤ)]

def portData (hd : 0 < d) (rate : NNReal) (p : unitInterval)
    (pair : BypassExtendedSources.Sources d × BypassExtendedSources.Routing d) :
    Points d × (Fin d → Marks d) :=
  (rewire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩)
    (RoutedPoissonLayerLaw.ports (Address d) rate p (BypassExtendedSources.sourceTail pair).1),
    (BypassExtendedSources.sourceTail pair).2)

theorem portData_preserving (hd : 0 < d) (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (portData hd rate p)
      ((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
        (FirstLevelSourceLaw.tailLaw d (d + 1) p))
      ((Measure.infinitePi (fun q : Address d × Bool =>
        EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p q.2))).prod
        (RatedButterfly.routingLaw d p)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  have hPorts : MeasurePreserving (RoutedPoissonLayerLaw.ports (Address d) rate p)
      (LCFSRoutedLayer.law (Address d) rate p) (Measure.infinitePi (fun q : Address d × Bool =>
        EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p q.2))) :=
    ⟨RoutedPoissonLayerLaw.measurable_ports _ rate p, RoutedPoissonLayerLaw.joint_law _ hr p⟩
  exact (((rewire_preserving (BypassPoissonBoundary.incomingStage ⟨0, hd⟩) rate p).comp hPorts).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw d p))).comp
      (BypassExtendedSources.sourceTail_preserving hr p)

theorem original_observation (hd : 0 < d) (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (t : ℝ) (n : ℕ) (hn : n + 1 ≤ d) :
    ∀ᵐ pair ∂((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
      (FirstLevelSourceLaw.tailLaw d (d + 1) p)),
      BypassWiredPrefixAccounting.prefixPopulation BypassPoissonBoundary.incomingStage
        (StationaryCouplingBase.external pair.1) (BypassExtendedSources.firstMarks pair.2) t (n + 1) hn =
      observation t n (by omega) (portData hd rate p pair) := by
  filter_upwards [BypassExtendedSources.ae_first_inputs hr p hp hp' hd] with pair hg
  let pts := RoutedPoissonLayerLaw.ports (Address d) rate p (BypassExtendedSources.sourceTail pair).1
  have hA (v : Address d) (port : Bool) : BypassLayerAccounting.routed
      (StationaryCouplingBase.external pair.1) (BypassExtendedSources.firstMarks pair.2 ⟨0, hd⟩) v port =
      PoissonFutureStream.stream (pts (v, port)) := by
    exact (hg v port).trans (decoded_arrival _)
  have hRoot : BypassLayerAccounting.population (StationaryCouplingBase.external pair.1)
      (BypassExtendedSources.firstMarks pair.2 ⟨0, hd⟩) t =
      BypassFirstMeanComparison.portPopulation t pts := by
    exact Finset.sum_congr rfl (fun v _ => congrArg (fun a => FifoPopulationAccounting.population a t) (hA v true))
  have hTail : BypassFirstStepDecomposition.tailInputs hd (StationaryCouplingBase.external pair.1) pair.2 =
      early (rewire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩) pts) := by
    funext v
    unfold BypassFirstStepDecomposition.tailInputs BypassLayerAccounting.incoming BypassLayerAccounting.departures
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [hA, hA]
    rfl
  rw [BypassFirstStepDecomposition.prefix_tail, hRoot, hTail]
  exact congrArg (fun root => root + BypassPrefixAccounting.prefixPopulation
      (early (rewire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩) pts))
      (fun s : Fin d => pair.2 s.succ) t n (by omega))
    (portPopulation_rewire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩) pts t).symm

theorem integral_left_eq (k : ℕ) (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (t : ℝ) (n : ℕ) (hn : n + 1 ≤ k + 1) (cap : NNReal) :
    (∫ pair, ClippedPopulation.clip cap (BypassWiredPrefixAccounting.prefixPopulation
      BypassPoissonBoundary.incomingStage pair.1 pair.2 t (n + 1) hn)
      ∂(Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) =
    ∫ pair, ClippedPopulation.clip cap (BypassFirstPopulationConversion.firstFIFO pair.1 t +
      BypassPrefixAccounting.prefixPopulation (BypassFirstPopulationConversion.early pair.1) pair.2 t n (by omega))
      ∂(BypassPSLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw (k + 1) p) := by
  have := BypassPSLayer.law_probability (Address (k + 1)) rate p hLoad
  have hOriginal := (BypassExtendedSources.ordinary_preserving (d := k + 1) hr p).hasLaw.integral_comp
    (((ClippedPopulation.measurable_clip cap).comp
      (BypassWiredOrdinaryHistory.measurable_prefix BypassPoissonBoundary.incomingStage t (n + 1) hn)).aestronglyMeasurable)
  have hData := (portData_preserving (d := k + 1) (by omega) hr p).hasLaw.integral_comp
    (((ClippedPopulation.measurable_clip cap).comp (measurable_observation t n (by omega))).aestronglyMeasurable)
  have hPS : MeasurePreserving (BypassPSLayer.inputs (Address (k + 1)))
      (BypassPSLayer.law (Address (k + 1)) rate p) (Measure.infinitePi
        (fun q : Address (k + 1) × Bool => EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p q.2))) :=
    ⟨BypassPSLayer.measurable_inputs _, BypassPSLayer.input_joint_law _ rate p hLoad⟩
  have hPSData := (hPS.prod (MeasurePreserving.id (RatedButterfly.routingLaw (k + 1) p))).hasLaw.integral_comp
    (((ClippedPopulation.measurable_clip cap).comp (measurable_observation t n (by omega))).aestronglyMeasurable)
  refine hOriginal.symm.trans ?_
  refine (integral_congr_ae ?_).trans (hData.trans hPSData.symm)
  filter_upwards [original_observation (d := k + 1) (by omega) hr p hp hp' t n hn] with pair hg
  exact congrArg (ClippedPopulation.clip cap) hg

end ButterflyQueues.BypassFirstObservationTransport
