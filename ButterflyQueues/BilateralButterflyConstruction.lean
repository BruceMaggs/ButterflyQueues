module
public import ButterflyQueues.RatedButterfly
public import ButterflyQueues.StationaryFirstMerge

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ButterflyQueues.BilateralButterflyConstruction
open Butterfly RatedButterfly

abbrev SourceSample := StationaryFirstLevel.Sample × ℝ
abbrev Sources (dimension : ℕ) := Address dimension → SourceSample

noncomputable def sourceLaw (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    Measure (Sources dimension) :=
  Measure.infinitePi (fun _ => FirstLevelDepartureStreams.samplingLaw rate p)

theorem sourceLaw_probability (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (sourceLaw dimension rate p) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  unfold sourceLaw
  infer_instance

noncomputable def configuration {dimension : ℕ} (sources : Sources dimension) :
    StationaryFirstMerge.Configuration dimension :=
  fun address => StationaryFirstLevel.state (sources address)

theorem measurable_configuration (dimension : ℕ) : Measurable (@configuration dimension) :=
  measurable_pi_iff.mpr (fun address => StationaryFirstLevel.measurable_state.comp
    (measurable_pi_apply address))

theorem sourceLaw_map_configuration (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate)
    (p : unitInterval) : (sourceLaw dimension rate p).map configuration =
      StationaryFirstMerge.law dimension rate p := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  change (Measure.infinitePi (fun _ : Address dimension =>
    FirstLevelDepartureStreams.samplingLaw rate p)).map
      (fun sources address => StationaryFirstLevel.state (sources address)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => StationaryFirstLevel.measurable_state)]
  simp_rw [FirstLevelDepartureStreams.samplingLaw_map_state hr p]
  rfl

def Represents {dimension : ℕ} {rate : ℝ≥0} {p : unitInterval}
    (initial : Outputs dimension rate p) (sources : Sources dimension) : Prop :=
  ∀ address port,
    (initial address port).time = FirstLevelDepartureStreams.indexedDeparture
      (sources address).1 (sources address).2 port ∧
    TwoSidedMerge.countingMeasure (initial address port).toStream =
      (configuration sources address port).map MarkedCampbell.departureEpoch

theorem ae_initial_representations (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂sourceLaw dimension rate p,
      ∃ initial : Outputs dimension rate p, Represents initial sources := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have hAll : ∀ᵐ sources ∂sourceLaw dimension rate p, ∀ address port,
      ∃ stream : TwoSidedMerge.Stream,
        stream.time = FirstLevelDepartureStreams.indexedDeparture
          (sources address).1 (sources address).2 port ∧
        TwoSidedMerge.countingMeasure stream =
          (StationaryFirstLevel.state (sources address) port).map MarkedCampbell.departureEpoch ∧
        ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
    rw [ae_all_iff]
    intro address
    rw [ae_all_iff]
    intro port
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address dimension => FirstLevelDepartureStreams.samplingLaw rate p)
        address).quasiMeasurePreserving.ae
          (FirstLevelDepartureStreams.regular_stationary_departures hr p hp hp' hLoad port)
  filter_upwards [hAll] with sources hSources
  choose stream hTime hCount hRate using hSources
  exact ⟨(fun address port => ⟨stream address port, hRate address port⟩),
    fun address port => ⟨hTime address port, hCount address port⟩⟩

noncomputable def law (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    Measure (Sources dimension × (Fin dimension → Address dimension → ℤ → Bool)) :=
  (sourceLaw dimension rate p).prod (RatedButterfly.routingLaw dimension p)

theorem law_probability (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (law dimension rate p) := by
  have := sourceLaw_probability dimension hr p
  unfold law
  infer_instance

/-- A pathwise finite-depth construction rooted in the actual stationary
first-level departure processes. At every extension the backward drift is
proved; it is not supplied as a queue-stability premise. -/
structure Construction {dimension : ℕ} {rate : ℝ≥0} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (sources : Sources dimension)
    (marks : Fin dimension → Address dimension → ℤ → Bool) where
  initial : Outputs dimension rate p
  represents : Represents initial sources
  good_marks : ∀ stage address, GoodMarks (marks stage address) p
  backward_drift : ∀ (stages : List (Fin dimension)) (stage : Fin dimension)
    (address : Address dimension) (port : Bool),
    RoutedFifo.Stable
      (incoming hr hp hp'
        (iterate hr hp hp' hLoad marks good_marks stages initial) stage address).time
      (marks stage address) port

theorem ae_construction (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂law dimension rate p,
      Nonempty (Construction hr hp hp' hLoad pair.1 pair.2) := by
  have := sourceLaw_probability dimension hr p
  have hInitial := (Measure.quasiMeasurePreserving_fst
    (μ := sourceLaw dimension rate p) (ν := RatedButterfly.routingLaw dimension p)).ae
      (ae_initial_representations dimension hr p hp hp' hLoad)
  have hMarks := (measurePreserving_snd (μ := sourceLaw dimension rate p)
    (ν := RatedButterfly.routingLaw dimension p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_all_stages_good dimension p)
  filter_upwards [hInitial, hMarks] with pair hPair hGood
  obtain ⟨initial, hRep⟩ := hPair
  exact ⟨⟨initial, hRep, hGood, fun stages stage address port =>
    every_level_backward_drift hr hp hp' hLoad pair.2 hGood initial stages stage address port⟩⟩

end ButterflyQueues.BilateralButterflyConstruction
