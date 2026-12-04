module
public import ButterflyQueues.CanonicalDeparture
public import ButterflyQueues.StationaryLayerClosure
public import ButterflyQueues.BilateralButterflyConstruction
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.ConcreteInitialLayer
open Butterfly

abbrev Arrays (dimension : ℕ) := Address dimension → Bool → ℤ → ℝ

noncomputable def encode {dimension : ℕ}
    (configuration : StationaryFirstMerge.Configuration dimension) :
    Arrays dimension := fun address port =>
  CanonicalDeparture.enumerate (StationaryFirstMerge.departures configuration address port)

theorem measurable_encode (dimension : ℕ) : Measurable (@encode dimension) :=
  measurable_pi_iff.mpr (fun address => measurable_pi_iff.mpr (fun port =>
    measurable_pi_iff.mpr (fun i => (CanonicalDeparture.measurable_enumerate i).comp
      (StationaryFirstMerge.measurable_departures dimension address port))))

noncomputable def law (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    Measure (Arrays dimension) :=
  (StationaryFirstMerge.law dimension rate p).map encode

theorem law_probability (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (law dimension rate p) := by
  have := StationaryFirstMerge.law_probability dimension hr p
  unfold law
  infer_instance

def Good {dimension : ℕ} (arrays : Arrays dimension) : Prop :=
  ∀ address port, TwoSidedMerge.Separated (arrays address port)

theorem measurableSet_good (dimension : ℕ) :
    MeasurableSet {arrays : Arrays dimension | Good arrays} := by
  have hSet : {arrays : Arrays dimension | Good arrays} = ⋂ address : Address dimension,
      ⋂ port : Bool,
        {arrays : Arrays dimension | TwoSidedMerge.Separated (arrays address port)} := by
    ext arrays
    simp [Good]
  rw [hSet]
  exact MeasurableSet.iInter (fun address => MeasurableSet.iInter (fun port =>
    CanonicalDeparture.measurableSet_separated _ (fun i =>
      (measurable_pi_apply i).comp
        ((measurable_pi_apply port).comp (measurable_pi_apply address)))))

def Rates {dimension : ℕ} (rate : ℝ≥0) (p : unitInterval) (arrays : Arrays dimension) : Prop :=
  ∀ address port i, Tendsto
    (fun n : ℕ => arrays address port (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)))

theorem measurableSet_rates (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    MeasurableSet {arrays : Arrays dimension | Rates rate p arrays} := by
  have hSet : {arrays : Arrays dimension | Rates rate p arrays} =
      ⋂ address : Address dimension, ⋂ port : Bool, ⋂ i : ℤ,
        {arrays : Arrays dimension | Tendsto
          (fun n : ℕ => arrays address port (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)))} := by
    ext arrays
    simp [Rates]
  rw [hSet]
  exact MeasurableSet.iInter (fun address => MeasurableSet.iInter (fun port =>
    MeasurableSet.iInter (fun i => measurableSet_tendsto _ (fun n => by
      have hA : Measurable (fun arrays : Arrays dimension => arrays address port (i - (n : ℤ))) :=
        (measurable_pi_apply (i - (n : ℤ))).comp
          ((measurable_pi_apply port).comp (measurable_pi_apply address))
      exact hA.div_const (n : ℝ)))))

theorem ae_first_separated {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate p,
      TwoSidedMerge.Separated
        (FirstLevelDepartureStreams.indexedDeparture pair.1 pair.2 port) := by
  apply FirstLevelDepartureStreams.ae_sampling_of_base hr p
  filter_upwards [StationaryFirstLevel.backward_drift hr p hLoad port,
    FirstLevelDepartureStreams.routing_density hr p port true,
    FirstLevelDepartureStreams.routing_density hr p port false]
      with sample hStable hForward hBackward
  intro phase
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  have hRec : BilateralSelection.Recurs (FirstLevelDepartureStreams.marks sample) port :=
    ⟨routing_infinite_of_density _ _ hPositive hForward,
      routing_infinite_of_density _ _ hPositive hBackward⟩
  apply RoutedFifo.separated_selectedDeparture _ _ _ _ hRec
  intro i
  rw [FirstLevelDepartureStreams.increment_eq]
  exact Loynes.pastSum_bounded _ _ (hStable i)

noncomputable def encodeSources {dimension : ℕ}
    (sources : BilateralButterflyConstruction.Sources dimension) :
    Arrays dimension := encode (BilateralButterflyConstruction.configuration sources)

theorem measurable_encodeSources (dimension : ℕ) : Measurable (@encodeSources dimension) :=
  (measurable_encode dimension).comp
    (BilateralButterflyConstruction.measurable_configuration dimension)

theorem sourceLaw_map_encode (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    (BilateralButterflyConstruction.sourceLaw dimension rate p).map encodeSources =
      law dimension rate p := by
  change (BilateralButterflyConstruction.sourceLaw dimension rate p).map
    (encode ∘ BilateralButterflyConstruction.configuration) = _
  rw [← Measure.map_map (measurable_encode dimension)
    (BilateralButterflyConstruction.measurable_configuration dimension),
    BilateralButterflyConstruction.sourceLaw_map_configuration dimension hr p]
  rfl

theorem ae_source_properties (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂BilateralButterflyConstruction.sourceLaw dimension rate p,
      Good (encodeSources sources) ∧ Rates rate p (encodeSources sources) ∧
      ∀ address port, CanonicalDeparture.points (encodeSources sources address port) =
        StationaryFirstMerge.departures
          (BilateralButterflyConstruction.configuration sources) address port := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have hAll : ∀ᵐ sources ∂BilateralButterflyConstruction.sourceLaw dimension rate p,
      ∀ address port, ∃ stream : TwoSidedMerge.Stream,
        TwoSidedMerge.Separated stream.time ∧
        TwoSidedMerge.countingMeasure stream =
          StationaryFirstMerge.departures
            (BilateralButterflyConstruction.configuration sources) address port ∧
        ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
    rw [ae_all_iff]
    intro address
    rw [ae_all_iff]
    intro port
    change ∀ᵐ sources ∂Measure.infinitePi
      (fun _ : Address dimension => FirstLevelDepartureStreams.samplingLaw rate p),
        ∃ stream : TwoSidedMerge.Stream, TwoSidedMerge.Separated stream.time ∧
          TwoSidedMerge.countingMeasure stream =
            (StationaryFirstLevel.state (sources address) port).map MarkedCampbell.departureEpoch ∧
          ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
            atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)))
    have hLocal : ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate p,
        ∃ stream : TwoSidedMerge.Stream, TwoSidedMerge.Separated stream.time ∧
          TwoSidedMerge.countingMeasure stream =
            (StationaryFirstLevel.state pair port).map MarkedCampbell.departureEpoch ∧
          ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
            atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
      filter_upwards [FirstLevelDepartureStreams.regular_stationary_departures
        hr p hp hp' hLoad port,
        ae_first_separated hr p hp hp' hLoad port] with pair hRegular hSep
      obtain ⟨stream, hTime, hCount, hRate⟩ := hRegular
      exact ⟨stream, hTime ▸ hSep, hCount, hRate⟩
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address dimension => FirstLevelDepartureStreams.samplingLaw rate p)
        address).quasiMeasurePreserving.ae hLocal
  filter_upwards [hAll] with sources hSources
  have hResults : ∀ address port,
      TwoSidedMerge.Separated (encodeSources sources address port) ∧
      (∀ i : ℤ, Tendsto
        (fun n : ℕ => encodeSources sources address port (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)))) ∧
      CanonicalDeparture.points (encodeSources sources address port) =
        StationaryFirstMerge.departures
          (BilateralButterflyConstruction.configuration sources) address port := by
    intro address port
    obtain ⟨stream, hSep, hCount, hRate⟩ := hSources address port
    have hPoints : CanonicalDeparture.points stream.time =
        StationaryFirstMerge.departures
          (BilateralButterflyConstruction.configuration sources) address port := hCount
    simp only [encodeSources, encode]
    rw [← hPoints]
    exact ⟨CanonicalDeparture.enumerate_separated stream.time hSep,
      CanonicalDeparture.enumerate_past_average stream.time hSep _ hRate,
      CanonicalDeparture.points_enumerate stream.time hSep⟩
  exact ⟨fun address port => (hResults address port).1,
    fun address port => (hResults address port).2.1,
    fun address port => (hResults address port).2.2⟩

noncomputable def timeShift {dimension : ℕ} (h : ℝ) (arrays : Arrays dimension) :
    Arrays dimension :=
  fun address port => CanonicalDeparture.enumerate
    ((CanonicalDeparture.points (arrays address port)).map (fun t => t + h))

theorem measurable_timeShift (dimension : ℕ) (h : ℝ) : Measurable (@timeShift dimension h) := by
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  exact measurable_pi_iff.mpr (fun address => measurable_pi_iff.mpr (fun port =>
    measurable_pi_iff.mpr (fun i => (CanonicalDeparture.measurable_enumerate i).comp
      ((Measure.measurable_map _ hMap).comp (CanonicalDeparture.measurable_points _
        (fun j => (measurable_pi_apply j).comp
          ((measurable_pi_apply port).comp (measurable_pi_apply address))))))))

noncomputable def offset {dimension : ℕ} (h : ℝ) (arrays : Arrays dimension)
    (address : Address dimension) (port : Bool) : ℤ :=
  CanonicalDeparture.normalizationOffset (fun j => arrays address port j + h)

theorem measurable_offset (dimension : ℕ) (h : ℝ) (address : Address dimension) (port : Bool) :
    Measurable (fun arrays : Arrays dimension => offset h arrays address port) := by
  apply CanonicalDeparture.measurable_normalizationOffset
  intro i
  have hA : Measurable (fun arrays : Arrays dimension => arrays address port i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply port).comp (measurable_pi_apply address))
  exact hA.add_const h

theorem timeShift_covariance {dimension : ℕ} (arrays : Arrays dimension) (hGood : Good arrays)
    (h : ℝ) (address : Address dimension) (port : Bool) (i : ℤ) :
    timeShift h arrays address port i =
      arrays address port (i + offset h arrays address port) + h :=
  CanonicalDeparture.enumerate_translate _ (hGood address port) h i

theorem good_timeShift {dimension : ℕ} (arrays : Arrays dimension) (hGood : Good arrays) (h : ℝ) :
    Good (timeShift h arrays) := by
  intro address port
  change TwoSidedMerge.Separated (CanonicalDeparture.enumerate
    ((CanonicalDeparture.points (arrays address port)).map (fun t => t + h)))
  rw [← CanonicalDeparture.points_translate]
  exact CanonicalDeparture.enumerate_separated _
    (CanonicalDeparture.separated_translate _ (hGood address port) h)

theorem ae_good (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ arrays ∂law dimension rate p, Good arrays := by
  rw [← sourceLaw_map_encode dimension hr p]
  apply (ae_map_iff (measurable_encodeSources dimension).aemeasurable
    (measurableSet_good dimension)).mpr
  filter_upwards [ae_source_properties dimension hr p hp hp' hLoad] with sources hSources
  exact hSources.1

theorem ae_rates (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ arrays ∂law dimension rate p, Rates rate p arrays := by
  rw [← sourceLaw_map_encode dimension hr p]
  apply (ae_map_iff (measurable_encodeSources dimension).aemeasurable
    (measurableSet_rates dimension rate p)).mpr
  filter_upwards [ae_source_properties dimension hr p hp hp' hLoad] with sources hSources
  exact hSources.2.1

theorem timeShift_preserving (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (h : ℝ) :
    MeasurePreserving (@timeShift dimension h) (law dimension rate p) (law dimension rate p) := by
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  have hCommute : (fun sources : BilateralButterflyConstruction.Sources dimension =>
      timeShift h (encodeSources sources)) =ᵐ[
        BilateralButterflyConstruction.sourceLaw dimension rate p]
      (encode ∘ StationaryFirstMerge.moveOrigin (-h) ∘
        BilateralButterflyConstruction.configuration) := by
    filter_upwards [ae_source_properties dimension hr p hp hp' hLoad] with sources hSources
    funext address port i
    change CanonicalDeparture.enumerate
      ((CanonicalDeparture.points (encodeSources sources address port)).map (fun t => t + h)) i = _
    rw [hSources.2.2 address port]
    change CanonicalDeparture.enumerate _ i = CanonicalDeparture.enumerate
      (StationaryFirstMerge.departures
        (StationaryFirstMerge.moveOrigin (-h)
          (BilateralButterflyConstruction.configuration sources))
          address port) i
    rw [StationaryFirstMerge.departures_covariance]
    have hFunction : (fun t : ℝ => t - -h) = (fun t => t + h) := by funext t; ring
    rw [hFunction]
  refine ⟨measurable_timeShift dimension h, ?_⟩
  calc
    (law dimension rate p).map (timeShift h) =
        ((BilateralButterflyConstruction.sourceLaw dimension rate p).map encodeSources).map
          (timeShift h) := by
          rw [sourceLaw_map_encode dimension hr p]
    _ = (BilateralButterflyConstruction.sourceLaw dimension rate p).map
        (timeShift h ∘ encodeSources) := Measure.map_map (measurable_timeShift dimension h)
          (measurable_encodeSources dimension)
    _ = (BilateralButterflyConstruction.sourceLaw dimension rate p).map
        (encode ∘ StationaryFirstMerge.moveOrigin (-h) ∘
          BilateralButterflyConstruction.configuration) :=
      Measure.map_congr hCommute
    _ = (((BilateralButterflyConstruction.sourceLaw dimension rate p).map
        BilateralButterflyConstruction.configuration).map
          (StationaryFirstMerge.moveOrigin (-h))).map encode := by
      rw [Measure.map_map (measurable_encode dimension)
        (StationaryFirstMerge.measurable_moveOrigin dimension (-h)),
        Measure.map_map ((measurable_encode dimension).comp
          (StationaryFirstMerge.measurable_moveOrigin dimension (-h)))
            (BilateralButterflyConstruction.measurable_configuration dimension)]
      rfl
    _ = law dimension rate p := by
      rw [BilateralButterflyConstruction.sourceLaw_map_configuration dimension hr p,
        (StationaryFirstMerge.moveOrigin_preserving dimension hr p (-h)).map_eq]
      rfl

abbrev Sample (dimension : ℕ) := {arrays : Arrays dimension // Good arrays}

noncomputable def goodLaw (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    Measure (Sample dimension) :=
  FullMeasureSubtype.law (law dimension rate p) {arrays | Good arrays}

theorem goodLaw_probability (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    IsProbabilityMeasure (goodLaw dimension rate p) := by
  have := law_probability dimension hr p
  exact FullMeasureSubtype.law_probability (measurableSet_good dimension)
    (ae_good dimension hr p hp hp' hLoad)

noncomputable def goodShift {dimension : ℕ} (h : ℝ) : Sample dimension → Sample dimension :=
  FullMeasureSubtype.lift (s := {arrays : Arrays dimension | Good arrays}) (timeShift h)
    (fun arrays hGood => good_timeShift arrays hGood h)

noncomputable def input (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    StationaryButterflyStep.Input dimension (Sample dimension) (goodLaw dimension rate p) where
  output sample address port := TwoSidedMerge.ofSeparated (sample.val address port)
    (sample.property address port)
  measurable_time address port i := (measurable_pi_apply i).comp
    ((measurable_pi_apply port).comp ((measurable_pi_apply address).comp measurable_subtypeVal))
  timeShift := goodShift
  preserving h := FullMeasureSubtype.lift_preserving (measurableSet_good dimension)
    (ae_good dimension hr p hp hp' hLoad) (timeShift h)
    (timeShift_preserving dimension hr p hp hp' hLoad h)
      (fun arrays hGood => good_timeShift arrays hGood h)
  offset h sample address port := offset h sample.val address port
  measurable_offset h address port :=
    (measurable_offset dimension h address port).comp measurable_subtypeVal
  covariance h sample address port i :=
    timeShift_covariance sample.val sample.property h address port i

/-- The concrete initial layer, with no supplied stationary-network input.
Its law is obtained from the equilibrium exponential-gap/Bernoulli source. -/
noncomputable def layer (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    StationaryLayerClosure.Layer dimension rate p := by
  refine
    { Sample := Sample dimension
      measurableSpace := inferInstance
      measure := goodLaw dimension rate p
      probability := goodLaw_probability dimension hr p hp hp' hLoad
      input := input dimension hr p hp hp' hLoad
      rates := ?_ }
  exact (FullMeasureSubtype.inclusion_preserving (measurableSet_good dimension)
    (ae_good dimension hr p hp hp' hLoad)).quasiMeasurePreserving.ae
      (ae_rates dimension hr p hp hp' hLoad)

/-- Service level zero is the first level; a level-n output is obtained by
extending along the first n butterfly stages. The terminal level has no service. -/
noncomputable def serviceLayer (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (level : Fin dimension) :
    StationaryLayerClosure.Layer dimension rate p :=
  StationaryLayerClosure.iterate hr hp hp' hLoad ((List.finRange dimension).take level.val)
    (layer dimension hr p hp hp' hLoad)

theorem serviceLayer_stationary (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (level : Fin dimension) (h : ℝ) :
    (StationaryLayerClosure.outputLaw (serviceLayer dimension hr p hp hp' hLoad level)).map
      (StationaryLayerClosure.translate h) =
        StationaryLayerClosure.outputLaw (serviceLayer dimension hr p hp hp' hLoad level) :=
  StationaryLayerClosure.outputLaw_stationary _ h

end ButterflyQueues.ConcreteInitialLayer
