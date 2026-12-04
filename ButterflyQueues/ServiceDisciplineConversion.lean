module
public import ButterflyQueues.FirstLevelConversion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace ButterflyQueues
namespace Butterfly

/-- A feasible unit-work service trace for each first-level output queue, fed by the
same locally routed arrivals as its FIFO counterpart. -/
abbrev FirstLevelService {dimension : ℕ} (hDimension : 0 < dimension) (routing : Routing dimension)
    (external : ExternalArrivals dimension) :=
  ∀ (address : Address dimension) (port : Bool), UnitServiceTraceTime
    (routedArrivals (routing ⟨0, hDimension⟩ address) port (external address))

/-- The first-level departure streams supplied by the service traces. -/
def firstServiceDepartures {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external) : FirstLevelDepartures dimension :=
  fun address port => (service address port).departure

/-- Departures in the network with the comparison discipline at level zero and FIFO everywhere below. -/
noncomputable def firstServiceNetworkDepartures {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external) (arc : Arc dimension) : ℕ → ArrivalTime :=
  firstReplacementDepartures routing external (firstServiceDepartures service) arc

/-- Arrivals in the same mixed-discipline network. -/
noncomputable def firstServiceNetworkArrivals {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external) :
    (level : ℕ) → level ≤ dimension → Address dimension → ℕ → ArrivalTime :=
  firstReplacementArrivals dimension routing external (firstServiceDepartures service)

/-- The local first-level inequality follows from single-queue service
feasibility. It is proved, not included in the definition of the service traces. -/
theorem firstLevel_fifo_le_service {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n)
    (stage : Fin dimension) (hStage : stage.val = 0) (address : Address dimension)
    (port : Bool) (n : ℕ) :
    fifoSwitchDepartures (routing stage address) (external address) port n ≤
      firstServiceDepartures service address port n := by
  have hStageEq : stage = ⟨0, hDimension⟩ := Fin.ext hStage
  subst stage
  exact (service address port).fifoDepartureTime_le
    (routedArrivals_monotone _ _ _ (hOrdered address))
    (fun k => le_routedArrivals _ _ _ 0 (hNonneg address) k) n

/-- Converting just the first level from FIFO to the comparison discipline cannot advance any
indexed departure anywhere in the butterfly. Both systems start empty, have
unit work and capacity, and share routing marks indexed by local arrival order. -/
theorem fifoDepartures_le_firstLevelService {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) (arc : Arc dimension) :
    ∀ n, fifoDepartures routing external arc n ≤ firstServiceNetworkDepartures service arc n := by
  exact fifoDepartures_le_firstReplacement routing external (firstServiceDepartures service)
    (firstLevel_fifo_le_service service hOrdered hNonneg) arc

/-- The corresponding arrival comparison holds at every vertex level too. -/
theorem fifoArrivals_le_firstLevelService {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) :
    ∀ (level : ℕ) (hLevel : level ≤ dimension) (address : Address dimension) (n : ℕ),
      fifoArrivals dimension routing external level hLevel address n ≤
        firstServiceNetworkArrivals service level hLevel address n := by
  exact fifoArrivals_le_firstReplacement dimension routing external (firstServiceDepartures service)
    (firstLevel_fifo_le_service service hOrdered hNonneg)

end Butterfly
end ButterflyQueues
