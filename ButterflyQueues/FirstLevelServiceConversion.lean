module
public import ButterflyQueues.CutPopulation
public import ButterflyQueues.ServiceDisciplineConversion
set_option linter.style.header false
@[expose] public section
namespace ButterflyQueues.Butterfly

/-- The existing discipline-neutral departure comparison also orders the
actual finite-window cut-accounting populations. -/
theorem fifoCutPopulation_le_firstLevelService {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (service : FirstLevelService hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) (cut : Fin dimension) (time : ℝ) :
    cutPopulation external (fifoDepartures routing external) cut time ≤
      cutPopulation external (firstServiceNetworkDepartures service) cut time :=
  cutPopulation_le_of_departures_le external _ _
    (fifoDepartures_le_firstLevelService service hOrdered hNonneg) cut time
    (fifoCutEvents_finite routing external cut time)
end ButterflyQueues.Butterfly
