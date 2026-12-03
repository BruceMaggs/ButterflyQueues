module

public import ButterflyQueues.FirstLevelConversion
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Counting packets that have not crossed a butterfly level

Departure-rank order implies an order of counts across every level cut. With
identical external arrivals this reverses the order of the outstanding
population before the cut. This is a cumulative population comparison, not
an assertion about each individual queue or matched packet identity.
-/

@[expose] public section

namespace ButterflyQueues
namespace Butterfly

/-- All arrival events from the external sources by an observation time. -/
def sourceEvents {dimension : ℕ} (external : ExternalArrivals dimension) (time : ℝ) :
    Set (Address dimension × ℕ) :=
  {event | external event.1 event.2 ≤ (time : ArrivalTime)}

/-- Completion events crossing the cut after one butterfly stage by a time.
All output ports of that stage are included, each with its own event rank. -/
def cutEvents {dimension : ℕ} (departures : Arc dimension → ℕ → ArrivalTime)
    (cut : Fin dimension) (time : ℝ) : Set (Address dimension × Bool × ℕ) :=
  {event | departures (cut, event.1, event.2.1) event.2.2 ≤ (time : ArrivalTime)}

/-- Population before a cut, by conservation accounting: external arrivals
minus completed crossings. Finite source events are required when using this
as an actual finite-window population. -/
noncomputable def cutPopulation {dimension : ℕ} (external : ExternalArrivals dimension)
    (departures : Arc dimension → ℕ → ArrivalTime) (cut : Fin dimension) (time : ℝ) : ℕ :=
  (sourceEvents external time).ncard - (cutEvents departures cut time).ncard

/-- An arc's nth FIFO departure cannot occur before time n+1. -/
theorem fifoDepartures_rank_lower {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (arc : Arc dimension) (n : ℕ) :
    (((n : ℝ) + 1 : ℝ) : ArrivalTime) ≤ fifoDepartures routing external arc n := by
  exact fifoDepartureTime_rank_lower _ n

/-- There are finitely many FIFO departures across any cut by a finite time. -/
theorem fifoCutEvents_finite {dimension : ℕ} (routing : Routing dimension)
    (external : ExternalArrivals dimension) (cut : Fin dimension) (time : ℝ) :
    (cutEvents (fifoDepartures routing external) cut time).Finite := by
  obtain ⟨bound, hBound⟩ := exists_nat_gt time
  have hFinite : (Set.univ ×ˢ (Set.univ ×ˢ
      (↑(Finset.range bound) : Set ℕ)) : Set (Address dimension × Bool × ℕ)).Finite :=
    Set.finite_univ.prod (Set.finite_univ.prod (Finset.range bound).finite_toSet)
  apply hFinite.subset
  intro event hEvent
  have hTime : (event.2.2 : ℝ) + 1 ≤ time :=
    WithTop.coe_le_coe.mp
      ((fifoDepartures_rank_lower routing external (cut, event.1, event.2.1) event.2.2).trans
        hEvent)
  have hIndex : event.2.2 < bound := by
    have hCast : (event.2.2 : ℝ) < (bound : ℝ) := by linarith
    exact_mod_cast hCast
  exact ⟨Set.mem_univ _, Set.mem_univ _, Finset.mem_range.mpr hIndex⟩

/-- If every departure in the early system is earlier, every late-system
completion by a time is also an early-system completion by that time. -/
theorem cutEvents_subset_of_departures_le {dimension : ℕ}
    (early late : Arc dimension → ℕ → ArrivalTime)
    (h : ∀ arc n, early arc n ≤ late arc n) (cut : Fin dimension) (time : ℝ) :
    cutEvents late cut time ⊆ cutEvents early cut time := by
  intro event hEvent
  exact (h (cut, event.1, event.2.1) event.2.2).trans hEvent

/-- Earlier departures imply no greater outstanding cut population. -/
theorem cutPopulation_le_of_departures_le {dimension : ℕ}
    (external : ExternalArrivals dimension) (early late : Arc dimension → ℕ → ArrivalTime)
    (h : ∀ arc n, early arc n ≤ late arc n) (cut : Fin dimension) (time : ℝ)
    (hFinite : (cutEvents early cut time).Finite) :
    cutPopulation external early cut time ≤ cutPopulation external late cut time := by
  have hCount := Set.ncard_le_ncard (cutEvents_subset_of_departures_le early late h cut time)
    hFinite
  exact Nat.sub_le_sub_left hCount _

/-- The first-level conversion increases the cut-accounting population at
every observation time, for the initially empty coupled networks. -/
theorem fifoCutPopulation_le_firstLevelPS {dimension : ℕ} {hDimension : 0 < dimension}
    {routing : Routing dimension} {external : ExternalArrivals dimension}
    (ps : FirstLevelPS hDimension routing external)
    (hOrdered : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n) (cut : Fin dimension) (time : ℝ) :
    cutPopulation external (fifoDepartures routing external) cut time ≤
      cutPopulation external (firstPSNetworkDepartures ps) cut time := by
  exact cutPopulation_le_of_departures_le external _ _
    (fifoDepartures_le_firstLevelPS ps hOrdered hNonneg) cut time
    (fifoCutEvents_finite routing external cut time)

end Butterfly
end ButterflyQueues
