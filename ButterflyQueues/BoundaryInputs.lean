module
public import ButterflyQueues.ConcreteInitialLayer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.FirstLevelDepartureStreams

/-- Only the port being enumerated needs positive routing probability.
The other port may be empty. -/
theorem regular_departures_positive_port {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (port : Bool) (hPositive : 0 < QueueInput.portProbability p port) :
    ∀ᵐ sample ∂StationaryFirstLevel.baseLaw rate p, ∀ phase : ℝ,
      ∃ stream : TwoSidedMerge.Stream, stream.time = indexedDeparture sample phase port ∧
        ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
  filter_upwards [backward_arrival_average hr p, forward_arrival_unbounded hr p,
    backward_work_average hr p port, routing_density hr p port true,
    routing_density hr p port false] with sample hArrival hFuture hWork hForward hBackward
  intro phase
  have hPortLoad := port_load hr p hLoad port
  have hRec : BilateralSelection.Recurs (marks sample) port :=
    ⟨routing_infinite_of_density _ _ hPositive hForward,
      routing_infinite_of_density _ _ hPositive hBackward⟩
  refine ⟨RoutedFifo.departureStream (arrival sample phase) (marks sample) port
    (rate : ℝ)⁻¹ (QueueInput.portProbability p port) hPositive hPortLoad
    (hArrival phase) hWork hRec hBackward (hFuture phase), rfl, ?_⟩
  exact RoutedFifo.selectedDeparture_past_average _ _ _ _ _ hPositive hPortLoad
    (hArrival phase) hWork hRec hBackward

theorem stationary_departures_positive_port {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (port : Bool) (hPositive : 0 < QueueInput.portProbability p port) :
    ∀ᵐ pair ∂samplingLaw rate p, ∃ stream : TwoSidedMerge.Stream,
      TwoSidedMerge.Separated stream.time ∧
      TwoSidedMerge.countingMeasure stream =
        (StationaryFirstLevel.state pair port).map MarkedCampbell.departureEpoch ∧
      ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
        atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
  apply ae_sampling_of_base hr p
  filter_upwards [regular_departures_positive_port hr p hLoad port hPositive,
    StationaryFirstLevel.backward_drift hr p hLoad port,
    routing_density hr p port true, routing_density hr p port false]
      with sample hRegular hStable hForward hBackward
  intro phase
  obtain ⟨stream, hTime, hRate⟩ := hRegular phase
  have hRec : BilateralSelection.Recurs (marks sample) port :=
    ⟨routing_infinite_of_density _ _ hPositive hForward,
      routing_infinite_of_density _ _ hPositive hBackward⟩
  have hBound (i : ℤ) : BddAbove (Set.range
      (Loynes.pastSum (RoutedFifo.increment (arrival sample phase) (marks sample) port) i)) := by
    rw [increment_eq]
    exact Loynes.pastSum_bounded _ _ (hStable i)
  have hSep := RoutedFifo.separated_selectedDeparture (arrival sample phase) (marks sample)
    port hBound hRec
  refine ⟨stream, hTime ▸ hSep, ?_, hRate⟩
  change CanonicalDeparture.points stream.time = _
  rw [hTime]
  exact countingMeasure_eq_output sample phase port hRec hStable

end ButterflyQueues.FirstLevelDepartureStreams

namespace ButterflyQueues.BoundaryInputs

def routingParameter (active : Bool) : unitInterval := if active then 1 else 0

@[simp] theorem active_probability (active : Bool) :
    QueueInput.portProbability (routingParameter active) active = 1 := by
  cases active <;> simp [routingParameter, QueueInput.portProbability]

@[simp] theorem inactive_probability (active : Bool) :
    QueueInput.portProbability (routingParameter active) (!active) = 0 := by
  cases active <;> simp [routingParameter, QueueInput.portProbability]

theorem load_iff (rate : ℝ≥0) (active : Bool) :
    (rate : ℝ) * max (routingParameter active : ℝ) (1 - (routingParameter active : ℝ)) < 1 ↔
      (rate : ℝ) < 1 := by
  cases active <;> simp [routingParameter]

theorem ae_marks_constant {rate : ℝ≥0} (hr : 0 < rate) (active : Bool) :
    ∀ᵐ sample ∂StationaryFirstLevel.baseLaw rate (routingParameter active),
      ∀ i : ℤ, (sample i).2 = active := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := StationaryFirstLevel.innovation_probability hr (routingParameter active)
  have hBern : bernoulliMeasure true false (routingParameter active) = Measure.dirac active := by
    cases active <;> simp [routingParameter]
  have hOne : ∀ᵐ x ∂StationaryFirstLevel.innovationLaw rate (routingParameter active), x.2 = active
    := by
    have hMark : ∀ᵐ mark ∂bernoulliMeasure true false (routingParameter active), mark = active := by
      rw [hBern]
      simp
    exact (measurePreserving_snd (μ := EquilibriumExponential.gapMeasure rate)
      (ν := bernoulliMeasure true false (routingParameter active))).quasiMeasurePreserving.ae hMark
  rw [ae_all_iff]
  intro i
  exact (QueueInput.coordinate_preserving
    (StationaryFirstLevel.innovationLaw rate (routingParameter active))
      i).quasiMeasurePreserving.ae hOne

theorem inactive_first_level_empty {rate : ℝ≥0} (hr : 0 < rate) (active : Bool) :
    ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate (routingParameter active),
      StationaryFirstLevel.state pair (!active) = 0 := by
  apply FirstLevelDepartureStreams.ae_sampling_of_base hr (routingParameter active)
  filter_upwards [ae_marks_constant hr active] with sample hMarks
  intro phase
  have hPackets : StationaryFirstLevel.packets (!active) (sample, phase) = fun _ => Sum.inl () := by
    funext i
    simp [StationaryFirstLevel.packets, hMarks i]
  change MarkedCampbell.countingMeasure _ = 0
  rw [hPackets]
  simp [MarkedCampbell.countingMeasure, MarkedCampbell.eventMeasure]

end ButterflyQueues.BoundaryInputs
