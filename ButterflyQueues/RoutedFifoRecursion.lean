module
public import ButterflyQueues.RegularRoutedOutput
public import ButterflyQueues.BilateralQueueRestriction

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.RoutedFifo

theorem no_mark_between_selected (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port) (i k : ℤ)
    (hLeft : BilateralSelection.index marks port i < k)
    (hRight : k < BilateralSelection.index marks port (i + 1)) : marks k ≠ port := by
  intro hk
  obtain ⟨j, rfl⟩ := BilateralSelection.index_surjective marks port k hk
  have hMono := BilateralSelection.index_strictMono marks port hRec
  have h1 := hMono.lt_iff_lt.mp hLeft
  have h2 := hMono.lt_iff_lt.mp hRight
  omega

theorem start_after_selected (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hMono : Monotone arrival) (hStable : Stable arrival marks port) (i : ℤ)
    (hMark : marks i = port) (n : ℕ)
    (hGap : ∀ k : ℤ, i < k → k < i + 1 + (n : ℤ) → marks k ≠ port) :
    arrival (i + 1 + (n : ℤ)) + waiting arrival marks port (i + 1 + (n : ℤ)) =
      max (arrival (i + 1 + (n : ℤ))) (departure arrival marks port i) := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [start_recursion arrival marks port hStable]
      have hWork : work marks port i = 1 := by simp [work, QueueInput.routedWork, hMark]
      rw [hWork]
      rfl
  | succ n ih =>
      have hIndex : i + 1 + ((n + 1 : ℕ) : ℤ) = (i + 1 + (n : ℤ)) + 1 := by omega
      have hWork : work marks port (i + 1 + (n : ℤ)) = 0 := by
        have hNo : marks (i + 1 + (n : ℤ)) ≠ port :=
          hGap (i + 1 + (n : ℤ)) (by omega) (by omega)
        simp only [work, QueueInput.routedWork, ite_eq_right hNo]
      have hEarlier := ih (by intro k hk hk'; exact hGap k hk (by omega))
      rw [hIndex, start_recursion arrival marks port hStable, hWork, add_zero, hEarlier,
        ← max_assoc, max_eq_left (hMono (by omega))]

/-- Selecting one port from the aggregate-work construction gives exactly
the ordinary unit FIFO recurrence on that port's own arrival subsequence. -/
theorem selectedDeparture_recursion (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hMono : Monotone arrival) (hStable : Stable arrival marks port)
    (hRec : BilateralSelection.Recurs marks port) (i : ℤ) :
    selectedDeparture arrival marks port (i + 1) =
      max (arrival (BilateralSelection.index marks port (i + 1)))
        (selectedDeparture arrival marks port i) + 1 := by
  let a := BilateralSelection.index marks port i
  let b := BilateralSelection.index marks port (i + 1)
  have hAB : a < b := (BilateralSelection.index_strictMono marks port hRec) (by omega)
  let n := (b - a - 1).toNat
  have hIndex : a + 1 + (n : ℤ) = b := by dsimp [n]; omega
  have hStart := start_after_selected arrival marks port hMono hStable a
    (BilateralSelection.index_mem marks port hRec i) n (by
      intro k hk hk'
      exact no_mark_between_selected marks port hRec i k hk (by omega))
  rw [hIndex] at hStart
  change arrival b + waiting arrival marks port b + 1 =
    max (arrival b) (departure arrival marks port a) + 1
  rw [hStart]

/-- The concrete stationary routed FIFO output can therefore be restricted
to a finite initial queue at any specified cut of its selected arrivals. -/
theorem selectedDeparture_restriction (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hMono : Monotone arrival) (hStable : Stable arrival marks port)
    (hRec : BilateralSelection.Recurs marks port) (cut : ℤ)
    (hFuture : ∀ n : ℕ, 0 ≤ arrival (BilateralSelection.index marks port (cut + (n : ℤ))))
    (n : ℕ) :
    FifoInitialState.departure
      (fun k : ℕ => arrival (BilateralSelection.index marks port (cut + (k : ℤ))))
      (max 0 (selectedDeparture arrival marks port (cut - 1))) n =
        selectedDeparture arrival marks port (cut + (n : ℤ)) :=
  TailCoupling.bilateral_departure_restriction
    (fun i => arrival (BilateralSelection.index marks port i))
    (selectedDeparture arrival marks port)
    (selectedDeparture_recursion arrival marks port hMono hStable hRec) cut hFuture n

end ButterflyQueues.RoutedFifo
