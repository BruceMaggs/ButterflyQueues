module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Nat.Nth

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Shared routing of departure events

Restricting two event sequences to shared positions preserves time order.
The butterfly applies routing marks by local arrival order before enqueueing;
marks are not attached to fixed packet identities across coupled networks.
-/

public section

namespace ButterflyQueues

variable {Time : Type*} [Preorder Time]

/-- Select departures by their position in the departure sequence.
The same `index` is used for both systems; packet arrival identities do not enter. -/
def selectDepartures {I : Type*} (index : I → ℕ)
    (departure : ℕ → Time) : I → Time :=
  fun i => departure (index i)

/-- A shared selection of departure positions preserves pointwise time order. -/
theorem selectDepartures_mono {I : Type*} (index : I → ℕ)
    (early late : ℕ → Time) (h : ∀ n, early n ≤ late n) :
    ∀ i, selectDepartures index early i ≤ selectDepartures index late i := by
  intro i
  exact h (index i)

/-- A departure event assigned to `port` by the routing sequence.
The natural-number index is its position among all departures, starting at zero.
This type also handles ports with finitely many departures, or none. -/
abbrev PortEvent (routing : ℕ → Bool) (port : Bool) :=
  {n : ℕ // routing n = port}

/-- Departure times restricted to a port, indexed by its departure events.
Both systems use exactly the same routing marks in global departure order. -/
def portDepartures (routing : ℕ → Bool) (port : Bool)
    (departure : ℕ → Time) : PortEvent routing port → Time :=
  selectDepartures Subtype.val departure

/-- Each corresponding departure on a port occurs no later in the early system. -/
theorem portDepartures_mono (routing : ℕ → Bool) (port : Bool)
    (early late : ℕ → Time) (h : ∀ n, early n ≤ late n) :
    ∀ event, portDepartures routing port early event ≤
      portDepartures routing port late event := by
  exact selectDepartures_mono Subtype.val early late h

/-- An increasing selection of departures all assigned to one port.
Using `Fin count` avoids assuming that a port receives infinitely many packets.
The selection may be any ordered subsequence, including the first `count` events. -/
structure PortSelection (routing : ℕ → Bool) (port : Bool) (count : ℕ) where
  index : Fin count → ℕ
  increasing : StrictMono index
  assigned : ∀ i, routing (index i) = port

namespace PortSelection

/-- In particular, the same ordered selection on a port preserves departure order. -/
theorem departure_mono
    {routing : ℕ → Bool} {port : Bool} {count : ℕ}
    (selection : PortSelection routing port count)
    (early late : ℕ → Time) (h : ∀ n, early n ≤ late n) :
    ∀ i, early (selection.index i) ≤ late (selection.index i) := by
  exact selectDepartures_mono selection.index early late h

end PortSelection

/-- Whether the zero-indexed kth routing mark for a port exists.
For infinite port usage the condition holds for every k; for finite usage it
holds exactly below the number of marks. -/
def HasPortEvent (routing : ℕ → Bool) (port : Bool) (k : ℕ) : Prop :=
  ∀ h : (Set.ofPred (fun n => routing n = port)).Finite, k < h.toFinset.card

/-- Route by local event order, padding with top when a port has no more events.
The routing sequence is shared across the coupled systems, not attached to
fixed packet identities. -/
noncomputable def routedArrivals {T : Type*} [Preorder T] [OrderTop T]
    (routing : ℕ → Bool) (port : Bool) (arrival : ℕ → T) (k : ℕ) : T := by
  classical
  exact if HasPortEvent routing port k then
    selectDepartures (Nat.nth (fun n => routing n = port)) arrival k else ⊤

/-- Shared routing preserves the coordinatewise time comparison, even for
ports with finitely many events or none. -/
theorem routedArrivals_mono {T : Type*} [Preorder T] [OrderTop T]
    (routing : ℕ → Bool) (port : Bool) (early late : ℕ → T)
    (h : ∀ n, early n ≤ late n) :
    ∀ k, routedArrivals routing port early k ≤ routedArrivals routing port late k := by
  classical
  intro k
  by_cases hk : HasPortEvent routing port k
  · simp only [routedArrivals, ite_eq_left hk]
    exact selectDepartures_mono _ early late h k
  · simp only [routedArrivals, ite_eq_right hk, le_refl]

/-- Routing a chronologically ordered stream gives an ordered port stream. -/
theorem routedArrivals_monotone {T : Type*} [Preorder T] [OrderTop T]
    (routing : ℕ → Bool) (port : Bool) (arrival : ℕ → T)
    (h : Monotone arrival) : Monotone (routedArrivals routing port arrival) := by
  classical
  intro i j hij
  by_cases hj : HasPortEvent routing port j
  · have hi : HasPortEvent routing port i := fun hf => lt_of_le_of_lt hij (hj hf)
    simp only [routedArrivals, ite_eq_left hi, ite_eq_left hj, selectDepartures]
    exact h (Nat.nth_le_nth' hij hj)
  · simp only [routedArrivals, ite_eq_right hj]
    exact le_top

/-- Every input event assigned to a port appears there, at the index equal to
the number of earlier marks for that port. No events are omitted. -/
theorem routedArrivals_at_event {T : Type*} [Preorder T] [OrderTop T]
    (routing : ℕ → Bool) (port : Bool) (arrival : ℕ → T)
    (n : ℕ) (hn : routing n = port) :
    routedArrivals routing port arrival (Nat.count (fun i => routing i = port) n) =
      arrival n := by
  classical
  have hk : HasPortEvent routing port (Nat.count (fun i => routing i = port) n) :=
    fun hf => Nat.count_lt_card hf hn
  simp only [routedArrivals, ite_eq_left hk, selectDepartures,
    Nat.nth_count (p := fun i => routing i = port) hn]

/-- A common lower bound on arrivals also bounds every routed arrival. -/
theorem le_routedArrivals {T : Type*} [Preorder T] [OrderTop T]
    (routing : ℕ → Bool) (port : Bool) (arrival : ℕ → T) (bound : T)
    (h : ∀ i, bound ≤ arrival i) (k : ℕ) :
    bound ≤ routedArrivals routing port arrival k := by
  classical
  by_cases hk : HasPortEvent routing port k
  · simp only [routedArrivals, ite_eq_left hk, selectDepartures]
    exact h _
  · simp only [routedArrivals, ite_eq_right hk]
    exact le_top

/-- An infinite port stream has no padded events. -/
theorem routedArrivals_eq_of_infinite {T : Type*} [Preorder T] [OrderTop T]
    (routing : ℕ → Bool) (port : Bool) (arrival : ℕ → T)
    (hInfinite : (Set.ofPred (fun i => routing i = port)).Infinite) (n : ℕ) :
    routedArrivals routing port arrival n = arrival (Nat.nth (fun i => routing i = port) n) := by
  have hEvent : HasPortEvent routing port n := fun hFinite => (hInfinite hFinite).elim
  simp only [routedArrivals, ite_eq_left hEvent, selectDepartures]

end ButterflyQueues
