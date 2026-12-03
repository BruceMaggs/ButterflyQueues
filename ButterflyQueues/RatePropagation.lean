module
public import ButterflyQueues.RoutingInput
public import ButterflyQueues.MergeRate
public import ButterflyQueues.FifoRate
public import ButterflyQueues.FifoNetwork
public import ButterflyQueues.SourceArrivals

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory
open scoped Topology

namespace ButterflyQueues

/-- Real event times of one routed output when its routing frequency is
positive. `routedArrivals_coe_of_density` identifies the selected arrivals with
the top-padded input used by the FIFO network. -/
noncomputable def routedRealDepartures (routing : ℕ → Bool) (port : Bool)
    (arrival : ℕ → ℝ) : ℕ → ℝ :=
  fifoDeparture (fun n => arrival (Nat.nth (fun i => routing i = port) n))

theorem routedRealDepartures_coe (routing : ℕ → Bool) (port : Bool)
    (arrival : ℕ → ℝ) (frequency : ℝ) (hPositive : 0 < frequency)
    (hDensity : Tendsto (fun n => (Nat.count (fun i => routing i = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 frequency)) (n : ℕ) :
    fifoSwitchDepartures routing (fun k => (arrival k : WithTop ℝ)) port n =
      (routedRealDepartures routing port arrival n : WithTop ℝ) := by
  unfold fifoSwitchDepartures routedRealDepartures
  have hArrivals : routedArrivals routing port (fun k => (arrival k : WithTop ℝ)) =
      fun k => (arrival (Nat.nth (fun i => routing i = port) k) : WithTop ℝ) := by
    funext k
    exact routedArrivals_coe_of_density routing port arrival frequency hPositive hDensity k
  rw [hArrivals, fifoDepartureTime_coe]

theorem fifoDeparture_monotone (arrival : ℕ → ℝ) : Monotone (fifoDeparture arrival) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [fifoDeparture_succ]
  exact (le_max_right _ _).trans (by linarith)

theorem routedRealDepartures_average (routing : ℕ → Bool) (port : Bool)
    (arrival : ℕ → ℝ) (mean frequency : ℝ) (hPositive : 0 < frequency)
    (hLoad : frequency < mean)
    (hArrival : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean))
    (hDensity : Tendsto (fun n => (Nat.count (fun i => routing i = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 frequency)) :
    Tendsto (fun n => routedRealDepartures routing port arrival n / (n : ℝ))
      atTop (𝓝 (mean * frequency⁻¹)) := by
  apply fifoDeparture_average
  · have h := (lt_div_iff₀ hPositive).mpr (show 1 * frequency < mean by simpa)
    simpa only [div_eq_mul_inv] using h
  · exact selectedArrival_average arrival (fun i => routing i = port)
      mean frequency hPositive hArrival hDensity

/-- One rate-propagation step in the FIFO butterfly. Independent inputs are
not needed here: long-run routing frequencies and predecessor arrival rates
suffice. The two incoming edges use opposite output ports. -/
theorem fifoButterfly_merge_average (left right : ℕ → ℝ)
    (leftRouting rightRouting : ℕ → Bool) (mean p : ℝ)
    (hp : 0 < p) (hpOne : p < 1)
    (hLoad : max p (1 - p) < mean)
    (hLeft : Tendsto (fun n => left n / (n : ℝ)) atTop (𝓝 mean))
    (hRight : Tendsto (fun n => right n / (n : ℝ)) atTop (𝓝 mean))
    (hStraight : Tendsto
      (fun n => (Nat.count (fun i => leftRouting i = false) n : ℝ) / (n : ℝ))
      atTop (𝓝 (1 - p)))
    (hVertical : Tendsto
      (fun n => (Nat.count (fun i => rightRouting i = true) n : ℝ) / (n : ℝ))
      atTop (𝓝 p)) :
    Tendsto (fun n => mergeArrivals
      (routedRealDepartures leftRouting false left)
      (routedRealDepartures rightRouting true right) n / (n : ℝ)) atTop (𝓝 mean) := by
  have hq : 0 < 1 - p := sub_pos.mpr hpOne
  have hMean : 0 < mean := hp.trans ((le_max_left _ _).trans_lt hLoad)
  have hL := routedRealDepartures_average leftRouting false left mean (1 - p) hq
    ((le_max_right _ _).trans_lt hLoad) hLeft hStraight
  have hR := routedRealDepartures_average rightRouting true right mean p hp
    ((le_max_left _ _).trans_lt hLoad) hRight hVertical
  have hMerged := mergeArrivals_average _ _ (mean * (1 - p)⁻¹) (mean * p⁻¹)
    (fifoDeparture_monotone _) (fifoDeparture_monotone _)
    (mul_pos hMean (inv_pos.mpr hq)) (mul_pos hMean (inv_pos.mpr hp)) hL hR
  have hIdentity : (mean * (1 - p)⁻¹) * (mean * p⁻¹) /
      (mean * (1 - p)⁻¹ + mean * p⁻¹) = mean := by
    field_simp; ring
  rw [hIdentity] at hMerged
  exact hMerged

namespace Butterfly

/-- The finite-real representation used when both routing probabilities are
positive. Its identification with `fifoArrivals` is proved below. -/
noncomputable def realFifoArrivals (d : ℕ) (routing : Routing d)
    (external : Address d → ℕ → ℝ) :
    (level : ℕ) → level ≤ d → Address d → ℕ → ℝ
  | 0, _, address => external address
  | level + 1, hLevel, address =>
      let stage : Fin d := ⟨level, Nat.lt_of_succ_le hLevel⟩
      let previous := realFifoArrivals d routing external level (Nat.le_of_succ_le hLevel)
      mergeArrivals
        (routedRealDepartures (routing stage address) false (previous address))
        (routedRealDepartures (routing stage (flipBit stage address)) true
          (previous (flipBit stage address)))

theorem realFifoArrivals_average (d : ℕ) (routing : Routing d)
    (external : Address d → ℕ → ℝ) (mean p : ℝ)
    (hp : 0 < p) (hpOne : p < 1) (hLoad : max p (1 - p) < mean)
    (hExternal : ∀ address,
      Tendsto (fun n => external address n / (n : ℝ)) atTop (𝓝 mean))
    (hRouting : ∀ stage address port,
      Tendsto (fun n => (Nat.count (fun i => routing stage address i = port) n : ℝ) /
        (n : ℝ)) atTop (𝓝 (if port then p else 1 - p))) :
    ∀ level (hLevel : level ≤ d) address,
      Tendsto (fun n => realFifoArrivals d routing external level hLevel address n /
        (n : ℝ)) atTop (𝓝 mean) := by
  intro level
  induction level with
  | zero => intro hLevel address; exact hExternal address
  | succ level ih =>
      intro hLevel address
      exact fifoButterfly_merge_average _ _ _ _ mean p hp hpOne hLoad
        (ih (Nat.le_of_succ_le hLevel) address)
        (ih (Nat.le_of_succ_le hLevel) _)
        (hRouting _ address false) (hRouting _ _ true)

theorem realFifoArrivals_coe (d : ℕ) (routing : Routing d)
    (external : Address d → ℕ → ℝ) (p : ℝ) (hp : 0 < p) (hpOne : p < 1)
    (hRouting : ∀ stage address port,
      Tendsto (fun n => (Nat.count (fun i => routing stage address i = port) n : ℝ) /
        (n : ℝ)) atTop (𝓝 (if port then p else 1 - p))) :
    ∀ level (hLevel : level ≤ d) address n,
      fifoArrivals d routing (fun a k => (external a k : ArrivalTime))
        level hLevel address n =
      (realFifoArrivals d routing external level hLevel address n : ArrivalTime) := by
  intro level
  induction level with
  | zero => intro hLevel address n; rfl
  | succ level ih =>
      intro hLevel address n
      let stage : Fin d := ⟨level, Nat.lt_of_succ_le hLevel⟩
      let hPrev := Nat.le_of_succ_le hLevel
      have hA : fifoArrivals d routing (fun a k => (external a k : ArrivalTime))
          level hPrev address = fun n =>
          (realFifoArrivals d routing external level hPrev address n : ArrivalTime) :=
        funext (ih hPrev address)
      have hB : fifoArrivals d routing (fun a k => (external a k : ArrivalTime))
          level hPrev (flipBit stage address) = fun n =>
          (realFifoArrivals d routing external level hPrev (flipBit stage address) n :
            ArrivalTime) := funext (ih hPrev (flipBit stage address))
      simp only [fifoArrivals, realFifoArrivals]
      rw [hA, hB]
      have hL := funext (routedRealDepartures_coe (routing stage address) false
        (realFifoArrivals d routing external level hPrev address) (1 - p)
        (sub_pos.mpr hpOne) (hRouting stage address false))
      have hR := funext (routedRealDepartures_coe (routing stage (flipBit stage address))
        true (realFifoArrivals d routing external level hPrev (flipBit stage address))
        p hp (hRouting stage (flipBit stage address) true))
      rw [hL, hR, mergeArrivals_coe]

end Butterfly

namespace QueueInput

/-- External renewal inputs and all local routing sequences are sampled
independently. Nodes are indexed by their stage and butterfly address. -/
noncomputable def butterflyInputLaw (d : ℕ) (rate : ℝ) (p : unitInterval) :=
  (externalInputLaw (Butterfly.Address d) rate p).prod
    (routingInputLaw (Fin d × Butterfly.Address d) p)

abbrev ButterflyInput (d : ℕ) :=
  (Butterfly.Address d → ℤ → ℝ × Bool) ×
    ((Fin d × Butterfly.Address d) → ℤ → Bool)

def sampleRouting {d : ℕ} (ω : ButterflyInput d) : Butterfly.Routing d :=
  fun stage address n => ω.2 (stage, address) (n : ℤ)

def sampleExternal {d : ℕ} (ω : ButterflyInput d) : Butterfly.ExternalArrivals d :=
  fun address n => (sourceArrival (ω.1 address) n : ArrivalTime)

/-- Uniform long-run arrival gaps at every vertex of the actual FIFO butterfly.
All routing frequencies are derived from the sampled independent routing law.
This is a forward, initially empty event-stream theorem. It does not assert
existence of the continuous-time stationary network. -/
theorem butterfly_arrival_average (d : ℕ) {rate : ℝ} (hr : 0 < rate)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hpOne : (p : ℝ) < 1)
    (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ ω ∂butterflyInputLaw d rate p, ∀ level (hLevel : level ≤ d)
      (address : Butterfly.Address d), ∃ arrivals : ℕ → ℝ,
        (∀ n, Butterfly.fifoArrivals d (sampleRouting ω) (sampleExternal ω)
          level hLevel address n = (arrivals n : ArrivalTime)) ∧
        Tendsto (fun n => arrivals n / (n : ℝ)) atTop (𝓝 rate⁻¹) := by
  have := innovationLaw_probability hr p
  have hSources : IsProbabilityMeasure (externalInputLaw (Butterfly.Address d) rate p) := by
    unfold externalInputLaw
    infer_instance
  have hExternal := (measurePreserving_fst
    (μ := externalInputLaw (Butterfly.Address d) rate p)
    (ν := routingInputLaw (Fin d × Butterfly.Address d) p)).quasiMeasurePreserving.ae
    (external_arrivals_regular (Butterfly.Address d) hr p)
  have hRouting := (measurePreserving_snd
    (μ := externalInputLaw (Butterfly.Address d) rate p)
    (ν := routingInputLaw (Fin d × Butterfly.Address d) p)).quasiMeasurePreserving.ae
    (all_routing_frequencies (Fin d × Butterfly.Address d) p)
  have hGapLoad : max (p : ℝ) (1 - (p : ℝ)) < rate⁻¹ := by
    have h : max (p : ℝ) (1 - (p : ℝ)) < 1 / rate :=
      (lt_div_iff₀ hr).mpr (by simpa only [mul_comm] using hLoad)
    simpa only [one_div] using h
  filter_upwards [hExternal, hRouting] with ω hExt hRoute
  have hFrequency : ∀ stage address port,
      Tendsto (fun n => (Nat.count (fun i => sampleRouting ω stage address i = port) n : ℝ) /
        (n : ℝ)) atTop (𝓝 (if port then (p : ℝ) else 1 - (p : ℝ))) := by
    intro stage address port
    simpa only [sampleRouting, portProbability] using hRoute (stage, address) port
  intro level hLevel address
  refine ⟨Butterfly.realFifoArrivals d (sampleRouting ω)
    (fun address => sourceArrival (ω.1 address)) level hLevel address, ?_, ?_⟩
  · exact Butterfly.realFifoArrivals_coe d (sampleRouting ω) _ (p : ℝ)
      hp hpOne hFrequency level hLevel address
  · exact Butterfly.realFifoArrivals_average d (sampleRouting ω) _ rate⁻¹ (p : ℝ)
      hp hpOne hGapLoad (fun address => (hExt address).2.2.2)
      hFrequency level hLevel address

/-- At every output queue of the actual initially empty network, the offered
unit work has strictly negative forward drift. This verifies the G/G/1 load
condition without declaring downstream inputs Poisson or independent. -/
theorem butterfly_queue_forward_drift (d : ℕ) {rate : ℝ} (hr : 0 < rate)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hpOne : (p : ℝ) < 1)
    (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ ω ∂butterflyInputLaw d rate p, ∀ arc : Butterfly.Arc d,
      ∃ arrivals : ℕ → ℝ,
        (∀ n, routedArrivals (sampleRouting ω arc.1 arc.2.1) arc.2.2
          (Butterfly.fifoArrivals d (sampleRouting ω) (sampleExternal ω)
            arc.1.val (Nat.le_of_lt arc.1.isLt) arc.2.1) n = (arrivals n : ArrivalTime)) ∧
        Tendsto (fun n => arrivals n / (n : ℝ))
          atTop (𝓝 (rate⁻¹ * (portProbability p arc.2.2)⁻¹)) ∧
        1 < rate⁻¹ * (portProbability p arc.2.2)⁻¹ ∧
        Tendsto (Loynes.forwardSum (unitWorkNetInput arrivals)) atTop atBot := by
  have := innovationLaw_probability hr p
  have hSources : IsProbabilityMeasure (externalInputLaw (Butterfly.Address d) rate p) := by
    unfold externalInputLaw
    infer_instance
  have hRouting := (measurePreserving_snd
    (μ := externalInputLaw (Butterfly.Address d) rate p)
    (ν := routingInputLaw (Fin d × Butterfly.Address d) p)).quasiMeasurePreserving.ae
    (all_routing_frequencies (Fin d × Butterfly.Address d) p)
  filter_upwards [butterfly_arrival_average d hr p hp hpOne hLoad, hRouting]
    with ω hArrivals hMarks
  intro arc
  obtain ⟨arrival, hArrival, hMean⟩ :=
    hArrivals arc.1.val (Nat.le_of_lt arc.1.isLt) arc.2.1
  have hPositive : 0 < portProbability p arc.2.2 := by
    cases arc.2.2 with
    | false => change 0 < 1 - (p : ℝ); exact sub_pos.mpr hpOne
    | true => change 0 < (p : ℝ); exact hp
  have hFrequency : Tendsto
      (fun n => (Nat.count (fun i => sampleRouting ω arc.1 arc.2.1 i = arc.2.2) n : ℝ) /
        (n : ℝ)) atTop (𝓝 (portProbability p arc.2.2)) :=
    hMarks (arc.1, arc.2.1) arc.2.2
  let selected := fun n => arrival (Nat.nth
    (fun i => sampleRouting ω arc.1 arc.2.1 i = arc.2.2) n)
  have hSelected := selectedArrival_average arrival
    (fun i => sampleRouting ω arc.1 arc.2.1 i = arc.2.2)
    rate⁻¹ (portProbability p arc.2.2) hPositive hMean hFrequency
  have hGapLoad : 1 < rate⁻¹ * (portProbability p arc.2.2)⁻¹ := by
    have hPortLoad := port_load_lt_one hr.le p hLoad arc.2.2
    have hGap : portProbability p arc.2.2 < 1 / rate :=
      (lt_div_iff₀ hr).mpr (by simpa only [mul_comm] using hPortLoad)
    have h := (lt_div_iff₀ hPositive).mpr (show 1 * portProbability p arc.2.2 < rate⁻¹ by
      simpa only [one_mul, one_div] using hGap)
    simpa only [div_eq_mul_inv] using h
  refine ⟨selected, ?_, hSelected, hGapLoad,
    unitWork_forward_drift selected _ hGapLoad hSelected⟩
  intro n
  rw [show Butterfly.fifoArrivals d (sampleRouting ω) (sampleExternal ω)
    arc.1.val (Nat.le_of_lt arc.1.isLt) arc.2.1 =
      fun n => (arrival n : ArrivalTime) from funext hArrival]
  exact routedArrivals_coe_of_density _ _ arrival _ hPositive hFrequency n

end QueueInput

end ButterflyQueues
