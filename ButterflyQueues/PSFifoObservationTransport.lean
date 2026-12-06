module
public import ButterflyQueues.RoutedPoissonLayerLaw
public import ButterflyQueues.PSFirstPrefixConversion
public import ButterflyQueues.FifoPopulationMeasurability
public import ButterflyQueues.ClippedPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PSFifoObservationTransport
open Butterfly ButterflyDecomposition TailCoupling
variable {d : ℕ}
abbrev PortSample (d : ℕ) := (((Address d × Bool) → Measure ℝ) × (Fin (d - 1) → Marks (d - 1)))

theorem integral_transport {A R : Type*} [Fintype A] [MeasurableSpace R]
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (routingLaw : Measure R) [IsProbabilityMeasure routingLaw]
    (f : ((A × Bool) → Measure ℝ) × R → ℝ) (hf : Measurable f) :
    (∫ pair, f (RoutedPoissonLayerLaw.ports A rate p pair.1, pair.2)
      ∂(RoutedPoissonLayerLaw.law A rate p).prod routingLaw) =
    ∫ pair, f (PSAuxiliaryLayer.inputs A rate p pair.1, pair.2)
      ∂(PSAuxiliaryLayer.law A rate p).prod routingLaw := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (RoutedPoissonLayerLaw.law A rate p) := by
    unfold RoutedPoissonLayerLaw.law
    infer_instance
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law A rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  have hOriginal : MeasurePreserving (RoutedPoissonLayerLaw.ports A rate p)
      (RoutedPoissonLayerLaw.law A rate p)
      (Measure.infinitePi (fun index : A × Bool => EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p index.2))) :=
    ⟨RoutedPoissonLayerLaw.measurable_ports A rate p, RoutedPoissonLayerLaw.joint_law A hr p⟩
  have hPS : MeasurePreserving (PSAuxiliaryLayer.inputs A rate p)
      (PSAuxiliaryLayer.law A rate p)
      (Measure.infinitePi (fun index : A × Bool => EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p index.2))) :=
    ⟨PSAuxiliaryLayer.measurable_inputs A rate p, PSAuxiliaryLayer.input_joint_law A rate p hLoad⟩
  exact ((hOriginal.prod (MeasurePreserving.id routingLaw)).hasLaw.integral_comp hf.aestronglyMeasurable).trans
    ((hPS.prod (MeasurePreserving.id routingLaw)).hasLaw.integral_comp hf.aestronglyMeasurable).symm

def left (fixed : Component d 1 (d - 1)) (points : (Address d × Bool) → Measure ℝ) (v : Address (d - 1)) :=
  points (assemble fixed v, false)
def right (stage : Fin d) (fixed : Component d 1 (d - 1))
    (points : (Address d × Bool) → Measure ℝ) (v : Address (d - 1)) :=
  points (flipBit stage (assemble fixed v), true)

def observation (stage : Fin d) (fixed : Component d 1 (d - 1)) (time : ℝ) (n : ℕ) (hn : n ≤ d - 1)
    (pair : (((Address d × Bool) → Measure ℝ) × (Fin (d - 1) → Marks (d - 1)))) : ENNReal :=
  LCFSFirstPrefixConversion.firstFifo (left fixed pair.1) (right stage fixed pair.1) time +
    FifoPrefixAccounting.prefixPopulation
      (LCFSFirstPrefixConversion.early (left fixed pair.1) (right stage fixed pair.1)) pair.2 time n hn

theorem measurable_observation (stage : Fin d) (fixed : Component d 1 (d - 1)) (time : ℝ)
    (n : ℕ) (hn : n ≤ d - 1) : Measurable (observation stage fixed time n hn) := by
  have hA (v : Address (d - 1)) (port : Bool) (j : ℕ) : Measurable
      (fun pair : (((Address d × Bool) → Measure ℝ) × (Fin (d - 1) → Marks (d - 1))) =>
        LCFSFinitePopulation.arrival (if port then right stage fixed pair.1 v else left fixed pair.1 v) 1 j) := by
    cases port
    · exact (LCFSFinitePopulation.measurable_arrival 1 j).comp ((measurable_pi_apply (assemble fixed v, false)).comp measurable_fst)
    · exact (LCFSFinitePopulation.measurable_arrival 1 j).comp ((measurable_pi_apply (flipBit stage (assemble fixed v), true)).comp measurable_fst)
  have hRoot : Measurable (fun pair : PortSample d => LCFSFirstPrefixConversion.firstFifo (left fixed pair.1) (right stage fixed pair.1) time) := by
    apply Finset.measurable_sum
    intro v hv
    exact (FifoPopulationMeasurability.queue _ (hA v false) time).add
      (FifoPopulationMeasurability.queue _ (hA v true) time)
  have hEarly : Measurable (fun pair : PortSample d => LCFSFirstPrefixConversion.early (left fixed pair.1) (right stage fixed pair.1)) := by
    apply measurable_pi_iff.mpr
    intro v
    apply measurable_pi_iff.mpr
    intro j
    exact TailCoupling.measurable_merge _ _
      (FifoInitialState.measurable_departure _ (fun _ => 0) (hA v false) measurable_const)
      (FifoInitialState.measurable_departure _ (fun _ => 0) (hA v true) measurable_const) j
  exact hRoot.add ((FifoPopulationMeasurability.prefix_population time n hn).comp (hEarly.prodMk measurable_snd))

theorem integral_fifo_eq (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (time : ℝ) (n : ℕ) (hn : n ≤ d - 1) :
    (∫ pair, ClippedPopulation.clip cap
      (LCFSFirstPrefixConversion.firstFifo (LCFSFirstPrefixConversion.componentLeft stage fixed pair.1)
        (LCFSFirstPrefixConversion.componentRight stage fixed pair.1) time +
        FifoPrefixAccounting.prefixPopulation (LCFSFirstPrefixConversion.early
          (LCFSFirstPrefixConversion.componentLeft stage fixed pair.1)
          (LCFSFirstPrefixConversion.componentRight stage fixed pair.1)) pair.2 time n hn)
      ∂(LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) =
    ∫ pair, ClippedPopulation.clip cap
      (PSFirstPrefixConversion.firstFifo (PSFirstPrefixConversion.componentLeft fixed pair.1)
        (PSFirstPrefixConversion.componentRight stage fixed pair.1) time +
        FifoPrefixAccounting.prefixPopulation (PSFirstPrefixConversion.early
          (PSFirstPrefixConversion.componentLeft fixed pair.1)
          (PSFirstPrefixConversion.componentRight stage fixed pair.1)) pair.2 time n hn)
      ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p) := by
  have h := integral_transport hr p hLoad (RatedButterfly.routingLaw (d - 1) p)
    (ClippedPopulation.clip cap ∘ observation stage fixed time n hn)
    ((ClippedPopulation.measurable_clip cap).comp (measurable_observation stage fixed time n hn))
  dsimp only [Function.comp_def, observation, left, right, RoutedPoissonLayerLaw.ports,
    RoutedPoissonLayerLaw.law, RoutedPoissonSourceLaw.ports,
    LCFSRoutedLayer.law, LCFSFirstPrefixConversion.componentLeft, LCFSFirstPrefixConversion.componentRight,
    LCFSMergedTails.leftInput, LCFSMergedTails.rightInput,
    PSAuxiliaryLayer.inputs, PSAuxiliarySwitch.inputs, PSFirstPrefixConversion.firstFifo,
    PSFirstPrefixConversion.early, PSFirstPrefixConversion.inputs,
    PSFirstPrefixConversion.componentLeft, PSFirstPrefixConversion.componentRight] at h ⊢
  exact h
def originalObservation (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (time : ℝ) (n : ℕ) (hn : n ≤ d - 1)
    (pair : RoutedPoissonLayerLaw.Sample (Address d) × (Fin (d - 1) → Marks (d - 1))) : ENNReal :=
  observation stage fixed time n hn (RoutedPoissonLayerLaw.ports (Address d) rate p pair.1, pair.2)

def psObservation (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (time : ℝ) (n : ℕ) (hn : n ≤ d - 1)
    (pair : PSAuxiliaryLayer.Sample (Address d) × (Fin (d - 1) → Marks (d - 1))) : ENNReal :=
  observation stage fixed time n hn (PSAuxiliaryLayer.inputs (Address d) rate p pair.1, pair.2)

theorem measurable_originalObservation (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (time : ℝ) (n : ℕ) (hn : n ≤ d - 1) : Measurable (originalObservation stage fixed rate p time n hn) :=
  (measurable_observation stage fixed time n hn).comp
    (((RoutedPoissonLayerLaw.measurable_ports (Address d) rate p).comp measurable_fst).prodMk measurable_snd)

theorem measurable_psObservation (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (time : ℝ) (n : ℕ) (hn : n ≤ d - 1) : Measurable (psObservation stage fixed rate p time n hn) :=
  (measurable_observation stage fixed time n hn).comp
    (((PSAuxiliaryLayer.measurable_inputs (Address d) rate p).comp measurable_fst).prodMk measurable_snd)

theorem integral_clips_eq (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (time : ℝ) (n : ℕ) (hn : n ≤ d - 1) :
    (∫ pair, ClippedPopulation.clip cap (originalObservation stage fixed rate p time n hn pair)
      ∂(RoutedPoissonLayerLaw.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) =
    ∫ pair, ClippedPopulation.clip cap (psObservation stage fixed rate p time n hn pair)
      ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p) :=
  integral_transport hr p hLoad (RatedButterfly.routingLaw (d - 1) p)
    (ClippedPopulation.clip cap ∘ observation stage fixed time n hn)
    ((ClippedPopulation.measurable_clip cap).comp (measurable_observation stage fixed time n hn))
end ButterflyQueues.PSFifoObservationTransport
