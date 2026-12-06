module
public import ButterflyQueues.FifoNetwork
public import ButterflyQueues.FifoServiceTimes
set_option linter.style.header false
@[expose] public section
open scoped NNReal
noncomputable section

namespace ButterflyQueues.BypassFifoNetwork
open Butterfly

/-! An empty-start butterfly with independent FIFO output servers: straight
transfers take zero time; diagonal transfers take one unit. Routing is by
local arrival rank. Finite and empty streams are padded with `⊤`. -/

def service (port : Bool) : ℝ≥0 := if port then 1 else 0

def switch (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime) (port : Bool) : ℕ → ArrivalTime :=
  FifoServiceTimes.departure (service port) (routedArrivals marks port arrival)

theorem switch_mono (marks : ℕ → Bool) (early late : ℕ → ArrivalTime)
    (h : ∀ n, early n ≤ late n) (port : Bool) :
    ∀ n, switch marks early port n ≤ switch marks late port n :=
  FifoServiceTimes.mono _ _ le_rfl _ _ (routedArrivals_mono marks port early late h)

theorem switch_monotone (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime) (port : Bool) :
    Monotone (switch marks arrival port) := FifoServiceTimes.monotone _ _

@[simp] theorem diagonal_eq (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime) :
    switch marks arrival true = fifoSwitchDepartures marks arrival true := by
  funext n
  exact FifoServiceTimes.unit_eq _ n

theorem straight_eq (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime)
    (hOrder : Monotone arrival) (hStart : 0 ≤ routedArrivals marks false arrival 0) :
    switch marks arrival false = routedArrivals marks false arrival := by
  funext n
  exact FifoServiceTimes.zero_eq _ (routedArrivals_monotone marks false arrival hOrder) hStart n

noncomputable def arrivals (d : ℕ) (marks : Routing d) (external : ExternalArrivals d) :
    (level : ℕ) → level ≤ d → Address d → ℕ → ArrivalTime
  | 0, _, address => external address
  | level + 1, hLevel, address =>
      let stage : Fin d := ⟨level, Nat.lt_of_succ_le hLevel⟩
      let previous := arrivals d marks external level (Nat.le_of_succ_le hLevel)
      mergeArrivals
        (switch (marks stage address) (previous address) false)
        (switch (marks stage (flipBit stage address)) (previous (flipBit stage address)) true)

def departures {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (arc : Arc d) : ℕ → ArrivalTime :=
  switch (marks arc.1 arc.2.1)
    (arrivals d marks external arc.1.val (Nat.le_of_lt arc.1.isLt) arc.2.1) arc.2.2

theorem arrivals_mono (d : ℕ) (marks : Routing d) (early late : ExternalArrivals d)
    (h : ∀ address n, early address n ≤ late address n) :
    ∀ level hLevel address n,
      arrivals d marks early level hLevel address n ≤ arrivals d marks late level hLevel address n := by
  intro level
  induction level with
  | zero => exact fun _ address n => h address n
  | succ level ih =>
    intro hLevel address
    apply mergeArrivals_mono
    · exact switch_mono _ _ _ (ih (Nat.le_of_succ_le hLevel) address) false
    · exact switch_mono _ _ _ (ih (Nat.le_of_succ_le hLevel) _) true

theorem departures_mono {d : ℕ} (marks : Routing d) (early late : ExternalArrivals d)
    (h : ∀ address n, early address n ≤ late address n) (arc : Arc d) :
    ∀ n, departures marks early arc n ≤ departures marks late arc n :=
  switch_mono _ _ _ (arrivals_mono d marks early late h arc.1.val
    (Nat.le_of_lt arc.1.isLt) arc.2.1) arc.2.2

theorem arrivals_monotone (d : ℕ) (marks : Routing d) (external : ExternalArrivals d)
    (h : ∀ address, Monotone (external address))
    (level : ℕ) (hLevel : level ≤ d) (address : Address d) :
    Monotone (arrivals d marks external level hLevel address) := by
  cases level with
  | zero => exact h address
  | succ level =>
    exact mergeArrivals_monotone _ _
      (switch_monotone _ _ false) (switch_monotone _ _ true)

theorem arrivals_nonneg (d : ℕ) (marks : Routing d) (external : ExternalArrivals d)
    (h : ∀ address n, 0 ≤ external address n)
    (level : ℕ) (hLevel : level ≤ d) (address : Address d) (n : ℕ) :
    0 ≤ arrivals d marks external level hLevel address n := by
  cases level with
  | zero => exact h address n
  | succ level =>
    apply le_trans ?_ (mergeArrivals_monotone _ _
      (switch_monotone _ _ false) (switch_monotone _ _ true) (Nat.zero_le n))
    rw [mergeArrivals_zero]
    exact le_min (FifoServiceTimes.nonneg _ _ 0) (FifoServiceTimes.nonneg _ _ 0)

def queueArrivals {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (arc : Arc d) : ℕ → ArrivalTime :=
  routedArrivals (marks arc.1 arc.2.1) arc.2.2
    (arrivals d marks external arc.1.val (Nat.le_of_lt arc.1.isLt) arc.2.1)

theorem queueArrivals_monotone {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hOrder : ∀ address, Monotone (external address)) (arc : Arc d) :
    Monotone (queueArrivals marks external arc) :=
  routedArrivals_monotone _ _ _ (arrivals_monotone d marks external hOrder _ _ _)

theorem queueArrivals_nonneg {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hNonneg : ∀ address n, 0 ≤ external address n) (arc : Arc d) (n : ℕ) :
    0 ≤ queueArrivals marks external arc n :=
  le_routedArrivals _ _ _ 0 (arrivals_nonneg d marks external hNonneg _ _ _) n

def present {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (arc : Arc d) (time : ℝ) : Set ℕ :=
  FifoServiceTimes.present (service arc.2.2) (queueArrivals marks external arc) time

/-- Straight queues have no resident packets in the actual finite network,
even though arrivals at downstream switches can occur at the same real time. -/
theorem straight_present_empty {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hOrder : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n)
    (stage : Fin d) (address : Address d) (time : ℝ) :
    present marks external (stage, address, false) time = ∅ :=
  FifoServiceTimes.zero_present _ (queueArrivals_monotone marks external hOrder _)
    (queueArrivals_nonneg marks external hNonneg _ 0) time

end ButterflyQueues.BypassFifoNetwork
