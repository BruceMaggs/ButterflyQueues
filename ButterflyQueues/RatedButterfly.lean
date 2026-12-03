module
public import ButterflyQueues.DownstreamDrift

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace ButterflyQueues.RatedButterfly
open Butterfly

/-- A regular bilateral stream carrying a proved backward mean gap. -/
structure RatedStream (mean : ℝ) extends TwoSidedMerge.Stream where
  past_average : ∀ i : ℤ, Tendsto (fun n : ℕ => time (i - (n : ℤ)) / (n : ℝ))
    atTop (𝓝 (-mean))

abbrev Outputs (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :=
  ∀ _address : Address dimension, ∀ port : Bool,
    RatedStream ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)

def GoodMarks (marks : ℤ → Bool) (p : unitInterval) : Prop :=
  (∀ port : Bool, ∀ i : ℤ,
    Tendsto (fun n => Loynes.pastSum (RoutedFifo.work marks port) i n / (n : ℝ))
      atTop (𝓝 (QueueInput.portProbability p port))) ∧
  (∀ port : Bool, Tendsto
    (fun n => (Nat.count (fun k => marks (k : ℤ) = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 (QueueInput.portProbability p port))) ∧
  (∀ port : Bool, Tendsto
    (fun n => (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 (QueueInput.portProbability p port)))

theorem ae_goodMarks (p : unitInterval) :
    ∀ᵐ marks ∂QueueInput.inputLaw (bernoulliMeasure true false p), GoodMarks marks p := by
  have hPast : ∀ᵐ marks ∂QueueInput.inputLaw (bernoulliMeasure true false p),
      ∀ port : Bool, ∀ i : ℤ,
        Tendsto (fun n => Loynes.pastSum (RoutedFifo.work marks port) i n / (n : ℝ))
          atTop (𝓝 (QueueInput.portProbability p port)) := by
    rw [ae_all_iff]
    exact QueueInput.routing_past_average p
  have hForward : ∀ᵐ marks ∂QueueInput.inputLaw (bernoulliMeasure true false p),
      ∀ port : Bool, Tendsto
        (fun n => (Nat.count (fun k => marks (k : ℤ) = port) n : ℝ) / (n : ℝ))
          atTop (𝓝 (QueueInput.portProbability p port)) := by
    rw [ae_all_iff]
    exact QueueInput.routingMark_average p
  have hBackward : ∀ᵐ marks ∂QueueInput.inputLaw (bernoulliMeasure true false p),
      ∀ port : Bool, Tendsto
        (fun n => (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℝ) / (n : ℝ))
          atTop (𝓝 (QueueInput.portProbability p port)) := by
    rw [ae_all_iff]
    exact QueueInput.routing_backward_density p
  filter_upwards [hPast, hForward, hBackward] with marks hP hF hB
  exact ⟨hP, hF, hB⟩

theorem ae_goodMarks_family (ι : Type*) [Countable ι] (p : unitInterval) :
    ∀ᵐ marks ∂QueueInput.routingInputLaw ι p, ∀ address : ι, GoodMarks (marks address) p := by
  rw [ae_all_iff]
  intro address
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => QueueInput.inputLaw (bernoulliMeasure true false p))
      address).quasiMeasurePreserving.ae
      (ae_goodMarks p)

variable {dimension : ℕ} {rate : ℝ≥0} {p : unitInterval}

noncomputable def incoming (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (output : Outputs dimension rate p) (stage : Fin dimension) (address : Address dimension) :
    RatedStream (rate : ℝ)⁻¹ where
  toStream := TwoSidedMerge.pointedMerge (output address false).toStream
    (output (flipBit stage address) true).toStream
  past_average := by
    intro i
    have h := TwoSidedMerge.pointedMerge_past_average (output address false).toStream
      (output (flipBit stage address) true).toStream
      ((rate : ℝ)⁻¹ * (QueueInput.portProbability p false)⁻¹)
      ((rate : ℝ)⁻¹ * (QueueInput.portProbability p true)⁻¹)
      (mul_pos (inv_pos.mpr hr)
        (inv_pos.mpr (FirstLevelDepartureStreams.port_positive p hp hp' false)))
      (mul_pos (inv_pos.mpr hr)
        (inv_pos.mpr (FirstLevelDepartureStreams.port_positive p hp hp' true)))
      (output address false).past_average (output (flipBit stage address) true).past_average i
    rw [StationaryButterflyStep.harmonic_port_mean hr p hp hp'] at h
    exact h

theorem future_of_stream (stream : TwoSidedMerge.Stream) :
    Tendsto (fun n : ℕ => stream.time (n : ℤ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro bound
  obtain ⟨j, hj⟩ := stream.future bound
  filter_upwards [eventually_ge_atTop j.toNat] with n hn
  exact hj.le.trans (stream.ordered (by omega))

theorem stage_backward_drift (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (output : Outputs dimension rate p) (stage : Fin dimension)
    (marks : Address dimension → ℤ → Bool)
    (hMarks : ∀ address, GoodMarks (marks address) p) (address : Address dimension) (port : Bool) :
    RoutedFifo.Stable (incoming hr hp hp' output stage address).time (marks address) port :=
  RoutedFifo.stable_of_average _ _ _ _ _
    (FirstLevelDepartureStreams.port_load hr p hLoad port)
    (incoming hr hp hp' output stage address).past_average ((hMarks address).1 port)

noncomputable def step (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (output : Outputs dimension rate p) (stage : Fin dimension)
    (marks : Address dimension → ℤ → Bool)
    (hMarks : ∀ address, GoodMarks (marks address) p) : Outputs dimension rate p := by
  intro address port
  let arrivals := incoming hr hp hp' output stage address
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  have hPortLoad := FirstLevelDepartureStreams.port_load hr p hLoad port
  have hRec : BilateralSelection.Recurs (marks address) port :=
    ⟨routing_infinite_of_density _ _ hPositive ((hMarks address).2.1 port),
      routing_infinite_of_density _ _ hPositive ((hMarks address).2.2 port)⟩
  refine ⟨RoutedFifo.departureStream arrivals.time (marks address) port
    (rate : ℝ)⁻¹ (QueueInput.portProbability p port) hPositive hPortLoad arrivals.past_average
    ((hMarks address).1 port) hRec ((hMarks address).2.2 port)
    (future_of_stream arrivals.toStream), ?_⟩
  exact RoutedFifo.selectedDeparture_past_average _ _ _ _ _ hPositive hPortLoad
    arrivals.past_average ((hMarks address).1 port) hRec ((hMarks address).2.2 port)

theorem step_time (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (output : Outputs dimension rate p) (stage : Fin dimension)
    (marks : Address dimension → ℤ → Bool)
    (hMarks : ∀ address, GoodMarks (marks address) p) (address : Address dimension)
    (port : Bool) (i : ℤ) :
    (step hr hp hp' hLoad output stage marks hMarks address port).time i =
      RoutedFifo.selectedDeparture (incoming hr hp hp' output stage address).time
        (marks address) port i := rfl

/-- Apply stages in order. A prefix of length n starting with level-zero
outputs constructs level-n outputs; use n < dimension for service levels. -/
noncomputable def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (marks : Fin dimension → Address dimension → ℤ → Bool)
    (hMarks : ∀ stage address, GoodMarks (marks stage address) p) :
    List (Fin dimension) → Outputs dimension rate p → Outputs dimension rate p
  | [], output => output
  | stage :: stages, output =>
      iterate hr hp hp' hLoad marks hMarks stages
        (step hr hp hp' hLoad output stage (marks stage) (hMarks stage))

theorem every_level_backward_drift
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (marks : Fin dimension → Address dimension → ℤ → Bool)
    (hMarks : ∀ stage address, GoodMarks (marks stage address) p)
    (initial : Outputs dimension rate p) (stages : List (Fin dimension))
    (stage : Fin dimension) (address : Address dimension) (port : Bool) :
    RoutedFifo.Stable
      (incoming hr hp hp' (iterate hr hp hp' hLoad marks hMarks stages initial) stage address).time
      (marks stage address) port :=
  stage_backward_drift hr hp hp' hLoad _ stage (marks stage) (hMarks stage) address port

noncomputable def routingLaw (dimension : ℕ) (p : unitInterval) :
    Measure (Fin dimension → Address dimension → ℤ → Bool) :=
  Measure.infinitePi (fun _ => QueueInput.routingInputLaw (Address dimension) p)

instance routingLaw_probability (dimension : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (routingLaw dimension p) := by unfold routingLaw; infer_instance

theorem ae_all_stages_good (dimension : ℕ) (p : unitInterval) :
    ∀ᵐ marks ∂routingLaw dimension p, ∀ stage address, GoodMarks (marks stage address) p := by
  rw [ae_all_iff]
  intro stage
  exact (measurePreserving_eval_infinitePi
    (fun _ : Fin dimension => QueueInput.routingInputLaw (Address dimension) p)
      stage).quasiMeasurePreserving.ae
      (ae_goodMarks_family (Address dimension) p)

end ButterflyQueues.RatedButterfly
