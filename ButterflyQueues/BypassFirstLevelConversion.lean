module
public import ButterflyQueues.BypassFifoNetwork
public import ButterflyQueues.PaddedServiceComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
noncomputable section
namespace ButterflyQueues.BypassFifoNetwork
open Butterfly
/-! First-level PS conversion for zero-straight/unit-diagonal FIFO networks.
Only the diagonal queues change discipline. Straight transfers remain instantaneous.
The downstream comparison uses the actual bypass FIFO recurrence. -/
/-- A replacement departure stream for each output queue of level zero. -/
abbrev FirstLevelDepartures (dimension : ℕ) :=
  Address dimension → Bool → ℕ → ArrivalTime

/-- Arrivals with replacement first-level departures and FIFO service below. -/
noncomputable def firstReplacementArrivals (dimension : ℕ) (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension) :
    (level : ℕ) → level ≤ dimension → Address dimension → ℕ → ArrivalTime
  | 0, _, address => external address
  | level + 1, hLevel, address =>
      let stage : Fin dimension := ⟨level, Nat.lt_of_succ_le hLevel⟩
      let previous := firstReplacementArrivals dimension routing external first level
        (Nat.le_of_succ_le hLevel)
      let departures := if level = 0 then first else
        fun address port => switch (routing stage address) (previous address) port
      mergeArrivals (departures address false) (departures (flipBit stage address) true)

/-- Arc departures in the replacement network. Only stage zero changes. -/
noncomputable def firstReplacementDepartures {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension)
    (arc : Arc dimension) : ℕ → ArrivalTime :=
  if arc.1.val = 0 then first arc.2.1 arc.2.2 else
    switch (routing arc.1 arc.2.1)
      (firstReplacementArrivals dimension routing external first arc.1.val
        (Nat.le_of_lt arc.1.isLt) arc.2.1) arc.2.2

/-- Later departures at the first level give later arrivals at every level. -/
theorem arrivals_le_firstReplacement (dimension : ℕ) (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension)
    (hFirst : ∀ (stage : Fin dimension), stage.val = 0 →
      ∀ address port n, switch (routing stage address) (external address) port n ≤
        first address port n) :
    ∀ (level : ℕ) (hLevel : level ≤ dimension) (address : Address dimension) (n : ℕ),
      arrivals dimension routing external level hLevel address n ≤
        firstReplacementArrivals dimension routing external first level hLevel address n := by
  intro level
  induction level with
  | zero =>
      intro _ _ _
      exact le_rfl
  | succ level ih =>
      intro hLevel address
      cases level with
      | zero =>
          apply mergeArrivals_mono
          · exact hFirst ⟨0, Nat.lt_of_succ_le hLevel⟩ rfl address false
          · exact hFirst ⟨0, Nat.lt_of_succ_le hLevel⟩ rfl _ true
      | succ level =>
          apply mergeArrivals_mono
          · apply switch_mono
            exact ih (Nat.le_of_succ_le hLevel) address
          · apply switch_mono
            exact ih (Nat.le_of_succ_le hLevel) _

/-- FIFO monotonicity propagates the first-level comparison to every arc. -/
theorem departures_le_firstReplacement {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension)
    (hFirst : ∀ (stage : Fin dimension), stage.val = 0 →
      ∀ address port n, switch (routing stage address) (external address) port n ≤
        first address port n)
    (arc : Arc dimension) :
    ∀ n, departures routing external arc n ≤
      firstReplacementDepartures routing external first arc n := by
  obtain ⟨⟨level, hLevel⟩, address, port⟩ := arc
  cases level with
  | zero =>
      exact hFirst ⟨0, hLevel⟩ rfl address port
  | succ level =>
      apply switch_mono
      exact arrivals_le_firstReplacement dimension routing external first hFirst (level + 1)
        (Nat.le_of_lt hLevel) address


/-- A feasible unit-work trace is needed only on the diagonal port. -/
abbrev FirstDiagonalService {d : ℕ} (hd : 0 < d) (marks : Routing d)
    (external : ExternalArrivals d) :=
  ∀ address : Address d, UnitServiceTraceTime
    (routedArrivals (marks ⟨0, hd⟩ address) true (external address))

def firstServiceDepartures {d : ℕ} {hd : 0 < d} {marks : Routing d}
    {external : ExternalArrivals d} (traces : FirstDiagonalService hd marks external) :
    FirstLevelDepartures d := fun address port =>
  if port then (traces address).departure
  else routedArrivals (marks ⟨0, hd⟩ address) false (external address)

theorem first_fifo_le_service {d : ℕ} {hd : 0 < d} {marks : Routing d}
    {external : ExternalArrivals d} (traces : FirstDiagonalService hd marks external)
    (hOrder : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n)
    (stage : Fin d) (hStage : stage.val = 0) (address : Address d) (port : Bool) (n : ℕ) :
    switch (marks stage address) (external address) port n ≤
      firstServiceDepartures traces address port n := by
  have hStageEq : stage = ⟨0, hd⟩ := Fin.ext hStage
  subst stage
  cases port
  · have hStart := le_routedArrivals (marks ⟨0, hd⟩ address) false (external address)
      0 (hNonneg address) 0
    rw [straight_eq _ _ (hOrder address) hStart]
    exact le_rfl
  · rw [diagonal_eq]
    exact (traces address).fifoDepartureTime_le
      (routedArrivals_monotone _ _ _ (hOrder address))
      (fun k => le_routedArrivals _ _ _ 0 (hNonneg address) k) n

/-- First-level feasible diagonal service delays every downstream bypass FIFO
departure. The departure-order inequality is derived from service feasibility. -/
theorem departures_le_first_service {d : ℕ} {hd : 0 < d} {marks : Routing d}
    {external : ExternalArrivals d} (traces : FirstDiagonalService hd marks external)
    (hOrder : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) (arc : Arc d) :
    ∀ n, departures marks external arc n ≤
      firstReplacementDepartures marks external (firstServiceDepartures traces) arc n :=
  departures_le_firstReplacement marks external (firstServiceDepartures traces)
    (first_fifo_le_service traces hOrder hNonneg) arc

/-- Specialization to genuine PS traces on the unit-service diagonal queues.
No trace is required for the instantaneous straight ports. -/
theorem departures_le_first_ps {d : ℕ} {hd : 0 < d} {marks : Routing d}
    {external : ExternalArrivals d}
    (ps : ∀ address : Address d, ProcessorSharingTraceTime
      (routedArrivals (marks ⟨0, hd⟩ address) true (external address)))
    (hOrder : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) (arc : Arc d) :
    ∀ n, departures marks external arc n ≤ firstReplacementDepartures marks external
      (firstServiceDepartures (fun address => (ps address).toUnitServiceTraceTime)) arc n :=
  departures_le_first_service (fun address => (ps address).toUnitServiceTraceTime) hOrder hNonneg arc

end ButterflyQueues.BypassFifoNetwork
