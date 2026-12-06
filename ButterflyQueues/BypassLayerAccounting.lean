module
public import ButterflyQueues.FifoLayerAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.BypassLayerAccounting
open Butterfly TailCoupling FiniteCountingWindows
variable {d : ℕ}

abbrev routed := @FifoLayerAccounting.routed
def inputCount (arrivals : Inputs d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, natMeasure (arrivals v) (Iic t)
abbrev empty := @FifoLayerAccounting.empty

def departures (arrivals : Inputs d) (marks : Marks d) (v : Address d) (port : Bool) : ℕ → ℝ :=
  if port then FifoInitialState.departure (routed arrivals marks v true) 0
  else routed arrivals marks v false

def incoming (stage : Fin d) (arrivals : Inputs d) (marks : Marks d) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (departures arrivals marks v false) (departures arrivals marks (flipBit stage v) true)

def population (arrivals : Inputs d) (marks : Marks d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, FifoPopulationAccounting.population (routed arrivals marks v true) t

def departureCount (arrivals : Inputs d) (marks : Marks d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, (natMeasure (departures arrivals marks v false) (Iic t) +
    natMeasure (departures arrivals marks v true) (Iic t))

def Regular (arrivals : Inputs d) : Prop :=
  ∀ v, Monotone (arrivals v) ∧ Tendsto (arrivals v) atTop atTop

theorem routed_monotone (arrivals : Inputs d) (marks : Marks d) (hReg : Regular arrivals)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (v : Address d) (port : Bool) :
    Monotone (routed arrivals marks v port) :=
  (hReg v).1.comp (Nat.nth_strictMono (hInfinite v port)).monotone

theorem routed_future (arrivals : Inputs d) (marks : Marks d) (hReg : Regular arrivals)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (v : Address d) (port : Bool) :
    Tendsto (routed arrivals marks v port) atTop atTop :=
  (hReg v).2.comp (Nat.nth_strictMono (hInfinite v port)).tendsto_atTop

theorem departures_monotone (arrivals : Inputs d) (marks : Marks d) (hReg : Regular arrivals)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (v : Address d) (port : Bool) :
    Monotone (departures arrivals marks v port) := by
  cases port
  · exact routed_monotone arrivals marks hReg hInfinite v false
  · exact TailCoupling.departure_monotone _ 0

theorem departures_future (arrivals : Inputs d) (marks : Marks d) (hReg : Regular arrivals)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (v : Address d) (port : Bool) :
    Tendsto (departures arrivals marks v port) atTop atTop := by
  cases port
  · exact routed_future arrivals marks hReg hInfinite v false
  · exact FifoLayerAccounting.deadline_future _

theorem incoming_regular (stage : Fin d) (arrivals : Inputs d) (marks : Marks d) (hReg : Regular arrivals)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) :
    Regular (incoming stage arrivals marks) := by
  intro v
  exact ⟨mergeArrivals_monotone _ _ (departures_monotone arrivals marks hReg hInfinite v false)
    (departures_monotone arrivals marks hReg hInfinite _ true),
    NatMergePoints.future (departures_monotone arrivals marks hReg hInfinite v false)
      (departures_monotone arrivals marks hReg hInfinite _ true)
      (departures_future arrivals marks hReg hInfinite v false)
      (departures_future arrivals marks hReg hInfinite _ true)⟩

theorem local_conservation (arrivals : Inputs d) (marks : Marks d)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) (v : Address d) :
    FifoPopulationAccounting.population (routed arrivals marks v true) t +
      (natMeasure (departures arrivals marks v false) (Iic t) +
        natMeasure (departures arrivals marks v true) (Iic t)) = natMeasure (arrivals v) (Iic t) := by
  change FifoPopulationAccounting.population (routed arrivals marks v true) t +
    (natMeasure (routed arrivals marks v false) (Iic t) +
      natMeasure (FifoInitialState.departure (routed arrivals marks v true) 0) (Iic t)) = _
  rw [add_left_comm, FifoPopulationAccounting.conservation]
  exact NatRoutingPoints.counts_eq _ _ (hInfinite v) _

theorem layer_conservation (arrivals : Inputs d) (marks : Marks d)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) :
    population arrivals marks t + departureCount arrivals marks t = inputCount arrivals t := by
  unfold population departureCount inputCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => local_conservation arrivals marks hInfinite t v)

theorem wiring_conservation (stage : Fin d) (arrivals : Inputs d) (marks : Marks d)
    (hReg : Regular arrivals) (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) :
    inputCount (incoming stage arrivals marks) t = departureCount arrivals marks t := by
  have hEach (v : Address d) : natMeasure (incoming stage arrivals marks v) (Iic t) =
      natMeasure (departures arrivals marks v false) (Iic t) +
        natMeasure (departures arrivals marks (flipBit stage v) true) (Iic t) :=
    NatMergePoints.counts_eq (departures_monotone arrivals marks hReg hInfinite v false)
      (departures_monotone arrivals marks hReg hInfinite _ true)
      (departures_future arrivals marks hReg hInfinite v false)
      (departures_future arrivals marks hReg hInfinite _ true) t
  unfold inputCount departureCount
  simp_rw [hEach]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm (flipBit stage) (flipBit_involutive stage))
    (fun v => natMeasure (departures arrivals marks v true) (Iic t))

theorem conservation (stage : Fin d) (arrivals : Inputs d) (marks : Marks d)
    (hReg : Regular arrivals) (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (t : ℝ) :
    population arrivals marks t + inputCount (incoming stage arrivals marks) t = inputCount arrivals t := by
  rw [wiring_conservation stage arrivals marks hReg hInfinite t, layer_conservation arrivals marks hInfinite t]


end ButterflyQueues.BypassLayerAccounting
