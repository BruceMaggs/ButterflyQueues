module
public import ButterflyQueues.BackwardMergeRate
public import ButterflyQueues.FirstLevelDepartureStreams
public import ButterflyQueues.StationaryButterflyStep

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ButterflyQueues.QueueInput

theorem routing_past_average (p : unitInterval) (port : Bool) :
    ∀ᵐ marks ∂inputLaw (bernoulliMeasure true false p), ∀ i : ℤ,
      Tendsto (fun n => Loynes.pastSum (RoutedFifo.work marks port) i n / (n : ℝ))
        atTop (𝓝 (portProbability p port)) := by
  rw [ae_all_iff]
  intro i
  have h := observable_average (bernoulliMeasure true false p) (routedWork port)
    (measurable_of_countable _) (integrable_bernoulliMeasure true false p _)
    (fun n : ℕ => i - 1 - (n : ℤ)) (by
      intro a b h; change i - 1 - (a : ℤ) = i - 1 - (b : ℤ) at h; omega)
  rw [integral_routedWork] at h
  exact h

theorem all_routing_past_averages (ι : Type*) [Countable ι] (p : unitInterval) :
    ∀ᵐ marks ∂routingInputLaw ι p, ∀ address : ι, ∀ port : Bool, ∀ i : ℤ,
      Tendsto (fun n => Loynes.pastSum (RoutedFifo.work (marks address) port) i n / (n : ℝ))
        atTop (𝓝 (portProbability p port)) := by
  rw [ae_all_iff]
  intro address
  rw [ae_all_iff]
  intro port
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => inputLaw (bernoulliMeasure true false p)) address).quasiMeasurePreserving.ae
      (routing_past_average p port)

theorem routing_backward_density (p : unitInterval) (port : Bool) :
    ∀ᵐ marks ∂inputLaw (bernoulliMeasure true false p),
      Tendsto (fun n => (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℝ) / (n : ℝ))
        atTop (𝓝 (portProbability p port)) := by
  have h := routing_past_average p port
  filter_upwards [h] with marks hMarks
  have hZero := hMarks 0
  simpa only [routing_count_eq_work, Loynes.pastSum, Loynes.forwardSum, zero_sub,
    RoutedFifo.work] using hZero

theorem all_routing_backward_densities (ι : Type*) [Countable ι] (p : unitInterval) :
    ∀ᵐ marks ∂routingInputLaw ι p, ∀ address : ι, ∀ port : Bool,
      Tendsto (fun n => (Nat.count (fun k => marks address (-1 - (k : ℤ)) = port) n : ℝ) /
        (n : ℝ)) atTop (𝓝 (portProbability p port)) := by
  rw [ae_all_iff]
  intro address
  rw [ae_all_iff]
  intro port
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => inputLaw (bernoulliMeasure true false p)) address).quasiMeasurePreserving.ae
      (routing_backward_density p port)

end ButterflyQueues.QueueInput

namespace ButterflyQueues.StationaryButterflyStep
open Butterfly TwoSidedMerge
variable {dimension : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def OutputRates (input : Input dimension Ω μ) (rate : ℝ≥0) (p : unitInterval) (ω : Ω) : Prop :=
  ∀ address : Address dimension, ∀ port : Bool, ∀ i : ℤ,
    Tendsto (fun n : ℕ => (input.output ω address port).time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)))

theorem harmonic_port_mean {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    let a := (rate : ℝ)⁻¹ * (QueueInput.portProbability p false)⁻¹
    let b := (rate : ℝ)⁻¹ * (QueueInput.portProbability p true)⁻¹
    a * b / (a + b) = (rate : ℝ)⁻¹ := by
  dsimp [QueueInput.portProbability]
  have hr' : (rate : ℝ) ≠ 0 := ne_of_gt hr
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp
  have hp1 : 1 - (p : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hp')
  field_simp
  ring

theorem merged_average (input : Input dimension Ω μ) (stage : Fin dimension)
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (ω : Ω)
    (hRates : OutputRates input rate p ω) (address : Address dimension) (i : ℤ) :
    Tendsto (fun n : ℕ => (merged input stage ω address).time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-(rate : ℝ)⁻¹)) := by
  have h := pointedMerge_past_average (input.output ω address false)
    (input.output ω (flipBit stage address) true)
    ((rate : ℝ)⁻¹ * (QueueInput.portProbability p false)⁻¹)
    ((rate : ℝ)⁻¹ * (QueueInput.portProbability p true)⁻¹)
    (mul_pos (inv_pos.mpr hr)
      (inv_pos.mpr (FirstLevelDepartureStreams.port_positive p hp hp' false)))
    (mul_pos (inv_pos.mpr hr)
      (inv_pos.mpr (FirstLevelDepartureStreams.port_positive p hp hp' true)))
    (hRates address false) (hRates (flipBit stage address) true) i
  rw [harmonic_port_mean hr p hp hp'] at h
  exact h

/-- Downstream drift follows from upstream rates and fresh routing strong laws.
No Poisson-output or independent-arrival-gap assumption is used. -/
theorem backward_drift_of_output_rates [IsProbabilityMeasure μ]
    (input : Input dimension Ω μ) (stage : Fin dimension)
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (hRates : ∀ᵐ ω ∂μ, OutputRates input rate p ω) :
    ∀ᵐ pair ∂sampleLaw p μ, ∀ address : Address dimension, ∀ port : Bool, ∀ i : ℤ,
      Tendsto (Loynes.pastSum (increment input stage port pair address) i) atTop atBot := by
  have hUpstream := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := QueueInput.routingInputLaw (Address dimension) p)).ae hRates
  have hMarks := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).quasiMeasurePreserving.ae
      (QueueInput.all_routing_past_averages (Address dimension) p)
  filter_upwards [hUpstream, hMarks] with pair hPair hMark
  intro address port
  exact RoutedFifo.stable_of_average (merged input stage pair.1 address).time (pair.2 address) port
    (rate : ℝ)⁻¹ (QueueInput.portProbability p port)
    (FirstLevelDepartureStreams.port_load hr p hLoad port)
    (merged_average input stage hr p hp hp' pair.1 hPair address) (hMark address port)

noncomputable def indexedOutput (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) (address : Address dimension) (port : Bool) : ℤ → ℝ :=
  RoutedFifo.selectedDeparture (merged input stage pair.1 address).time (pair.2 address) port

theorem measurable_indexedOutput (input : Input dimension Ω μ) (stage : Fin dimension)
    (address : Address dimension) (port : Bool) (i : ℤ) :
    Measurable (fun pair => indexedOutput input stage pair address port i) := by
  apply RoutedFifo.measurable_selectedDeparture
  · intro j
    exact (measurable_merged input stage address j).comp measurable_fst
  · intro j
    exact (measurable_pi_apply j).comp ((measurable_pi_apply address).comp measurable_snd)

theorem countingMeasure_indexedOutput (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) (address : Address dimension) (port : Bool)
    (hRec : BilateralSelection.Recurs (pair.2 address) port)
    (hStable : RoutedFifo.Stable (merged input stage pair.1 address).time (pair.2 address) port) :
    Measure.sum (fun i => Measure.dirac (indexedOutput input stage pair address port i)) =
      (snapshot input stage pair address port).map MarkedCampbell.departureEpoch := by
  trans Measure.sum (fun i => if pair.2 address i = port then
    Measure.dirac (RoutedFifo.departure (merged input stage pair.1 address).time
      (pair.2 address) port i) else 0)
  · exact BilateralSelection.sum_selected (pair.2 address) port hRec
      (fun i => Measure.dirac (RoutedFifo.departure (merged input stage pair.1 address).time
        (pair.2 address) port i))
  unfold snapshot MarkedCampbell.countingMeasure
  rw [Measure.map_sum MarkedCampbell.measurable_departureEpoch.aemeasurable]
  apply congrArg Measure.sum
  funext i
  by_cases hMark : pair.2 address i = port
  · simp only [hMark, ↓reduceIte, packets, MarkedCampbell.eventMeasure,
      Sum.elim_inr, Measure.map_dirac' MarkedCampbell.measurable_departureEpoch]
    have hW := RoutedFifo.waiting_nonneg _ _ _ hStable i
    change 0 ≤ waiting input stage port pair address i at hW
    unfold MarkedCampbell.departureEpoch duration
    rw [Real.coe_toNNReal _ (by linarith)]
    congr 1
    change (merged input stage pair.1 address).time i +
      waiting input stage port pair address i + 1 =
        (merged input stage pair.1 address).time i + (waiting input stage port pair address i + 1)
    ring
  · simp [hMark, packets, MarkedCampbell.eventMeasure]

theorem regular_output_of_output_rates [IsProbabilityMeasure μ]
    (input : Input dimension Ω μ) (stage : Fin dimension)
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (hRates : ∀ᵐ ω ∂μ, OutputRates input rate p ω) :
    ∀ᵐ pair ∂sampleLaw p μ, ∀ address : Address dimension, ∀ port : Bool,
      ∃ stream : Stream, stream.time = indexedOutput input stage pair address port ∧
        countingMeasure stream =
          (snapshot input stage pair address port).map MarkedCampbell.departureEpoch ∧
        ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
  have hUpstream := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := QueueInput.routingInputLaw (Address dimension) p)).ae hRates
  have hMarks := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).quasiMeasurePreserving.ae
      (QueueInput.all_routing_past_averages (Address dimension) p)
  have hForward := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).quasiMeasurePreserving.ae
      (QueueInput.all_routing_frequencies (Address dimension) p)
  have hBackward := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).quasiMeasurePreserving.ae
      (QueueInput.all_routing_backward_densities (Address dimension) p)
  filter_upwards [hUpstream, hMarks, hForward, hBackward] with pair hPair hMark hF hB
  intro address port
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  have hPortLoad := FirstLevelDepartureStreams.port_load hr p hLoad port
  have hRec : BilateralSelection.Recurs (pair.2 address) port :=
    ⟨routing_infinite_of_density _ _ hPositive (hF address port),
      routing_infinite_of_density _ _ hPositive (hB address port)⟩
  have hArrival := merged_average input stage hr p hp hp' pair.1 hPair address
  have hFuture : Tendsto (fun n : ℕ => (merged input stage pair.1 address).time (n : ℤ))
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro bound
    obtain ⟨j, hj⟩ := (merged input stage pair.1 address).future bound
    filter_upwards [eventually_ge_atTop j.toNat] with n hn
    exact hj.le.trans ((merged input stage pair.1 address).ordered (by omega))
  refine ⟨RoutedFifo.departureStream (merged input stage pair.1 address).time (pair.2 address) port
    (rate : ℝ)⁻¹ (QueueInput.portProbability p port) hPositive hPortLoad hArrival
    (hMark address port) hRec (hB address port) hFuture, rfl, ?_, ?_⟩
  · exact countingMeasure_indexedOutput input stage pair address port hRec
      (RoutedFifo.stable_of_average _ _ _ _ _ hPortLoad hArrival (hMark address port))
  · exact RoutedFifo.selectedDeparture_past_average _ _ _ _ _ hPositive hPortLoad hArrival
      (hMark address port) hRec (hB address port)

end ButterflyQueues.StationaryButterflyStep
