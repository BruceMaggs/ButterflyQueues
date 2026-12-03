module

public import ButterflyQueues.Butterfly
public import ButterflyQueues.Fifo
public import ButterflyQueues.Merge
public import ButterflyQueues.Routing

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Arrival monotonicity of FIFO butterfly networks

There are two independent unit-service FIFO output queues at every switch.
Routing mark k is applied to the kth local arrival at that switch, before
queueing. Both coupled networks use the same marks, without matching packet
identities. Incoming streams merge in chronological order; equal-time arrivals
are interchangeable for the indexed-time comparison.

All queues start empty, with servers available at time zero. Top denotes an
absent event, permitting empty or finite streams and arbitrary routing marks.
The network is defined by recursion through its actual butterfly stages.
The pathwise monotonicity theorem has no stochastic or stationarity assumptions;
passing to stationary processes remains a separate future result.
-/

@[expose] public section

namespace ButterflyQueues

/-- Apply shared local routing, then serve one output queue in FIFO order. -/
noncomputable def fifoSwitchDepartures (routing : ℕ → Bool)
    (arrival : ℕ → ArrivalTime) (port : Bool) : ℕ → ArrivalTime :=
  fifoDepartureTime (routedArrivals routing port arrival)

/-- Earlier local arrivals cannot delay departures on either output port. -/
theorem fifoSwitchDepartures_mono (routing : ℕ → Bool)
    (early late : ℕ → ArrivalTime) (h : ∀ n, early n ≤ late n) (port : Bool) :
    ∀ n, fifoSwitchDepartures routing early port n ≤
      fifoSwitchDepartures routing late port n := by
  apply fifoDepartureTime_mono
  exact routedArrivals_mono routing port early late h

namespace Butterfly

/-- Routing marks at each stage and switch, indexed by local arrival order.
False chooses the straight output, true the vertical output. -/
abbrev Routing (dimension : ℕ) := Fin dimension → Address dimension → ℕ → Bool

/-- External arrivals at the first level, with top padding for missing events. -/
abbrev ExternalArrivals (dimension : ℕ) := Address dimension → ℕ → ArrivalTime

/-- Arrivals at each vertex level, obtained by merging the two predecessor
output queues. Level d is terminal, after all d service stages. -/
noncomputable def fifoArrivals (dimension : ℕ) (routing : Routing dimension)
    (external : ExternalArrivals dimension) :
    (level : ℕ) → level ≤ dimension → Address dimension → ℕ → ArrivalTime
  | 0, _, address => external address
  | level + 1, hLevel, address =>
      let stage : Fin dimension := ⟨level, Nat.lt_of_succ_le hLevel⟩
      let previous := fifoArrivals dimension routing external level
        (Nat.le_of_succ_le hLevel)
      let other := flipBit stage address
      mergeArrivals
        (fifoSwitchDepartures (routing stage address) (previous address) false)
        (fifoSwitchDepartures (routing stage other) (previous other) true)

/-- Departures from an actual butterfly arc/output queue. -/
noncomputable def fifoDepartures {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (arc : Arc dimension) : ℕ → ArrivalTime :=
  fifoSwitchDepartures (routing arc.1 arc.2.1)
    (fifoArrivals dimension routing external arc.1.val (Nat.le_of_lt arc.1.isLt) arc.2.1)
    arc.2.2

/-- Advancing external arrivals advances every indexed arrival at every level.
The induction combines shared routing selection, FIFO service, and merging. -/
theorem fifoArrivals_mono (dimension : ℕ) (routing : Routing dimension)
    (early late : ExternalArrivals dimension)
    (h : ∀ address n, early address n ≤ late address n) :
    ∀ (level : ℕ) (hLevel : level ≤ dimension) (address : Address dimension) (n : ℕ),
      fifoArrivals dimension routing early level hLevel address n ≤
        fifoArrivals dimension routing late level hLevel address n := by
  intro level
  induction level with
  | zero =>
      intro _ address n
      exact h address n
  | succ level ih =>
      intro hLevel address
      apply mergeArrivals_mono
      · apply fifoSwitchDepartures_mono
        exact ih (Nat.le_of_succ_le hLevel) address
      · apply fifoSwitchDepartures_mono
        exact ih (Nat.le_of_succ_le hLevel) _

/-- Advancing external arrivals cannot delay any departure on any butterfly arc.
Both networks use the same routing marks and start with empty queues. -/
theorem fifoDepartures_mono {dimension : ℕ} (routing : Routing dimension)
    (early late : ExternalArrivals dimension)
    (h : ∀ address n, early address n ≤ late address n)
    (arc : Arc dimension) :
    ∀ n, fifoDepartures routing early arc n ≤ fifoDepartures routing late arc n := by
  apply fifoSwitchDepartures_mono
  exact fifoArrivals_mono dimension routing early late h arc.1.val
    (Nat.le_of_lt arc.1.isLt) arc.2.1

/-- Ordered external arrivals give ordered arrivals at every vertex level. -/
theorem fifoArrivals_monotone (dimension : ℕ) (routing : Routing dimension)
    (external : ExternalArrivals dimension)
    (h : ∀ address, Monotone (external address))
    (level : ℕ) (hLevel : level ≤ dimension) (address : Address dimension) :
    Monotone (fifoArrivals dimension routing external level hLevel address) := by
  cases level with
  | zero => exact h address
  | succ level =>
      apply mergeArrivals_monotone
      · exact fifoDepartureTime_monotone _
      · exact fifoDepartureTime_monotone _

/-- The input of each output FIFO queue is chronological whenever the external
streams are chronological. This validates the queue recurrence interpretation. -/
theorem fifoQueueArrivals_monotone {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension)
    (h : ∀ address, Monotone (external address)) (arc : Arc dimension) :
    Monotone (routedArrivals (routing arc.1 arc.2.1) arc.2.2
      (fifoArrivals dimension routing external arc.1.val
        (Nat.le_of_lt arc.1.isLt) arc.2.1)) := by
  apply routedArrivals_monotone
  exact fifoArrivals_monotone dimension routing external h arc.1.val
    (Nat.le_of_lt arc.1.isLt) arc.2.1

end Butterfly
end ButterflyQueues
