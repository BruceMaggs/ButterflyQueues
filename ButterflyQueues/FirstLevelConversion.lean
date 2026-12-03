module

public import ButterflyQueues.FifoNetwork
public import ButterflyQueues.PaddedServiceComparison

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Replacing the first FIFO level by processor sharing

The mixed network has the same external arrivals, wiring, and local routing
marks as the FIFO network. Only level-zero output queues change to PS; every
later queue remains FIFO. First prove the propagation theorem for arbitrary
later first-level departure streams, then derive that hypothesis from actual
feasible PS service traces rather than assuming departure dominance.

Queues start empty at time zero. Missing events occur at top, so finite and
empty output streams are covered. No Poisson, independence, stability, or
stationarity assumptions are needed for this deterministic comparison.
-/

@[expose] public section

namespace ButterflyQueues
namespace Butterfly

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
        fun address port => fifoSwitchDepartures (routing stage address) (previous address) port
      mergeArrivals (departures address false) (departures (flipBit stage address) true)

/-- Arc departures in the replacement network. Only stage zero changes. -/
noncomputable def firstReplacementDepartures {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension)
    (arc : Arc dimension) : ℕ → ArrivalTime :=
  if arc.1.val = 0 then first arc.2.1 arc.2.2 else
    fifoSwitchDepartures (routing arc.1 arc.2.1)
      (firstReplacementArrivals dimension routing external first arc.1.val
        (Nat.le_of_lt arc.1.isLt) arc.2.1) arc.2.2

/-- Later departures at the first level give later arrivals at every level. -/
theorem fifoArrivals_le_firstReplacement (dimension : ℕ) (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension)
    (hFirst : ∀ (stage : Fin dimension), stage.val = 0 →
      ∀ address port n, fifoSwitchDepartures (routing stage address) (external address) port n ≤
        first address port n) :
    ∀ (level : ℕ) (hLevel : level ≤ dimension) (address : Address dimension) (n : ℕ),
      fifoArrivals dimension routing external level hLevel address n ≤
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
          · apply fifoSwitchDepartures_mono
            exact ih (Nat.le_of_succ_le hLevel) address
          · apply fifoSwitchDepartures_mono
            exact ih (Nat.le_of_succ_le hLevel) _

/-- FIFO monotonicity propagates the first-level comparison to every arc. -/
theorem fifoDepartures_le_firstReplacement {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (first : FirstLevelDepartures dimension)
    (hFirst : ∀ (stage : Fin dimension), stage.val = 0 →
      ∀ address port n, fifoSwitchDepartures (routing stage address) (external address) port n ≤
        first address port n)
    (arc : Arc dimension) :
    ∀ n, fifoDepartures routing external arc n ≤
      firstReplacementDepartures routing external first arc n := by
  obtain ⟨⟨level, hLevel⟩, address, port⟩ := arc
  cases level with
  | zero =>
      exact hFirst ⟨0, hLevel⟩ rfl address port
  | succ level =>
      apply fifoSwitchDepartures_mono
      exact fifoArrivals_le_firstReplacement dimension routing external first hFirst (level + 1)
        (Nat.le_of_lt hLevel) address

/-- A genuine PS service trace for each first-level output queue, fed by the
same locally routed arrivals as its FIFO counterpart. -/
abbrev FirstLevelPS {dimension : ℕ} (hDimension : 0 < dimension) (routing : Routing dimension)
    (external : ExternalArrivals dimension) :=
  ∀ (address : Address dimension) (port : Bool), ProcessorSharingTraceTime
    (routedArrivals (routing ⟨0, hDimension⟩ address) port (external address))

/-- The first-level departure streams supplied by the PS traces. -/
def firstPSDepartures {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external) : FirstLevelDepartures dimension :=
  fun address port => (ps address port).departure

/-- Departures in the network with PS at level zero and FIFO everywhere below. -/
noncomputable def firstPSNetworkDepartures {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external) (arc : Arc dimension) : ℕ → ArrivalTime :=
  firstReplacementDepartures routing external (firstPSDepartures ps) arc

/-- Arrivals in the same mixed PS/FIFO network. -/
noncomputable def firstPSNetworkArrivals {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external) :
    (level : ℕ) → level ≤ dimension → Address dimension → ℕ → ArrivalTime :=
  firstReplacementArrivals dimension routing external (firstPSDepartures ps)

/-- The local first-level inequality follows from single-queue service
feasibility. It is proved, not included in the definition of the PS traces. -/
theorem firstLevel_fifo_le_ps {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n)
    (stage : Fin dimension) (hStage : stage.val = 0) (address : Address dimension)
    (port : Bool) (n : ℕ) :
    fifoSwitchDepartures (routing stage address) (external address) port n ≤
      firstPSDepartures ps address port n := by
  have hStageEq : stage = ⟨0, hDimension⟩ := Fin.ext hStage
  subst stage
  exact (ps address port).fifoDepartureTime_le
    (routedArrivals_monotone _ _ _ (hOrdered address))
    (fun k => le_routedArrivals _ _ _ 0 (hNonneg address) k) n

/-- Converting just the first level from FIFO to PS cannot advance any
indexed departure anywhere in the butterfly. Both systems start empty, have
unit work and capacity, and share routing marks indexed by local arrival order. -/
theorem fifoDepartures_le_firstLevelPS {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) (arc : Arc dimension) :
    ∀ n, fifoDepartures routing external arc n ≤ firstPSNetworkDepartures ps arc n := by
  exact fifoDepartures_le_firstReplacement routing external (firstPSDepartures ps)
    (firstLevel_fifo_le_ps ps hOrdered hNonneg) arc

/-- The corresponding arrival comparison holds at every vertex level too. -/
theorem fifoArrivals_le_firstLevelPS {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) :
    ∀ (level : ℕ) (hLevel : level ≤ dimension) (address : Address dimension) (n : ℕ),
      fifoArrivals dimension routing external level hLevel address n ≤
        firstPSNetworkArrivals ps level hLevel address n := by
  exact fifoArrivals_le_firstReplacement dimension routing external (firstPSDepartures ps)
    (firstLevel_fifo_le_ps ps hOrdered hNonneg)

end Butterfly
end ButterflyQueues
