module
public import ButterflyQueues.FifoPopulationAccounting
public import ButterflyQueues.NatRoutingPoints
public import ButterflyQueues.NatMergePoints
public import ButterflyQueues.AdaptiveNetworkRouting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.FifoLayerAccounting
open Butterfly TailCoupling FiniteCountingWindows
variable {d : ℕ}

def routed (arrivals : Inputs d) (marks : Marks d) (v : Address d) (port : Bool) : ℕ → ℝ :=
  NatRoutingPoints.select (arrivals v) (fun n => marks v (n : ℤ)) port

def departures (arrivals : Inputs d) (marks : Marks d) (v : Address d) (port : Bool) : ℕ → ℝ :=
  FifoInitialState.departure (routed arrivals marks v port) 0

def incoming (stage : Fin d) (arrivals : Inputs d) (marks : Marks d) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (departures arrivals marks v false) (departures arrivals marks (flipBit stage v) true)

def population (arrivals : Inputs d) (marks : Marks d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, (FifoPopulationAccounting.population (routed arrivals marks v false) t +
    FifoPopulationAccounting.population (routed arrivals marks v true) t)

def inputCount (arrivals : Inputs d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, natMeasure (arrivals v) (Iic t)

def departureCount (arrivals : Inputs d) (marks : Marks d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, (natMeasure (departures arrivals marks v false) (Iic t) +
    natMeasure (departures arrivals marks v true) (Iic t))

theorem local_conservation (arrivals : Inputs d) (marks : Marks d)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) (v : Address d) :
    (FifoPopulationAccounting.population (routed arrivals marks v false) t +
      FifoPopulationAccounting.population (routed arrivals marks v true) t) +
        (natMeasure (departures arrivals marks v false) (Iic t) +
          natMeasure (departures arrivals marks v true) (Iic t)) = natMeasure (arrivals v) (Iic t) := by
  calc
    _ = (FifoPopulationAccounting.population (routed arrivals marks v false) t +
          natMeasure (departures arrivals marks v false) (Iic t)) +
        (FifoPopulationAccounting.population (routed arrivals marks v true) t +
          natMeasure (departures arrivals marks v true) (Iic t)) := by ac_rfl
    _ = natMeasure (routed arrivals marks v false) (Iic t) +
        natMeasure (routed arrivals marks v true) (Iic t) := by
      unfold departures
      rw [FifoPopulationAccounting.conservation, FifoPopulationAccounting.conservation]
    _ = _ := NatRoutingPoints.counts_eq _ _ (hInfinite v) _

theorem layer_conservation (arrivals : Inputs d) (marks : Marks d)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) :
    population arrivals marks t + departureCount arrivals marks t = inputCount arrivals t := by
  unfold population departureCount inputCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => local_conservation arrivals marks hInfinite t v)

theorem deadline_lower (arrival : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) + 1 ≤ FifoInitialState.departure arrival 0 n := by
  induction n with
  | zero =>
    rw [FifoInitialState.departure_zero]
    simp only [Nat.cast_zero, zero_add]
    linarith [le_max_right (arrival 0) (0 : ℝ)]
  | succ n ih =>
    rw [FifoInitialState.departure_succ]
    push_cast
    linarith [le_max_right (arrival (n + 1)) (FifoInitialState.departure arrival 0 n)]

theorem deadline_future (arrival : ℕ → ℝ) : Tendsto (FifoInitialState.departure arrival 0) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNat : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h := deadline_lower arrival n
  linarith

/-- The actual two-port butterfly wiring conserves all completed
packets, including simultaneous events at either incoming port. -/
theorem wiring_conservation (stage : Fin d) (arrivals : Inputs d) (marks : Marks d) (t : ℝ) :
    inputCount (incoming stage arrivals marks) t = departureCount arrivals marks t := by
  have hEach (v : Address d) : natMeasure (incoming stage arrivals marks v) (Iic t) =
      natMeasure (departures arrivals marks v false) (Iic t) +
        natMeasure (departures arrivals marks (flipBit stage v) true) (Iic t) :=
    NatMergePoints.counts_eq (TailCoupling.departure_monotone _ 0) (TailCoupling.departure_monotone _ 0)
      (deadline_future _) (deadline_future _) t
  unfold inputCount departureCount
  simp_rw [hEach]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm (flipBit stage) (flipBit_involutive stage))
    (fun v => natMeasure (departures arrivals marks v true) (Iic t))

/-- A complete level's population is exactly the loss of cumulative
packet count between its input and the next level. -/
theorem conservation (stage : Fin d) (arrivals : Inputs d) (marks : Marks d)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) :
    population arrivals marks t + inputCount (incoming stage arrivals marks) t = inputCount arrivals t := by
  rw [wiring_conservation, layer_conservation arrivals marks hInfinite t]

def empty : InitialLayer d := fun _ _ => InitialQueue.empty

theorem output_empty (arrival : ℕ → ℝ) :
    TailCoupling.output InitialQueue.empty arrival = FifoInitialState.departure arrival 0 := by
  funext n
  simp only [TailCoupling.output, InitialQueue.empty, prepend, List.length_nil, Nat.not_lt_zero,
    ↓reduceDIte, Nat.sub_zero]

/-- These are the existing ordinary FIFO dynamics used in the proved
coupling and law-identification theorems. -/
theorem incoming_eq_singleStep (stage : Fin d) (arrivals : Inputs d) (marks : Marks d) :
    incoming stage arrivals marks = AdaptiveNetworkRouting.singleStep stage empty marks arrivals := by
  unfold incoming departures AdaptiveNetworkRouting.singleStep empty
  simp only [output_empty]
  rfl
end ButterflyQueues.FifoLayerAccounting
