module
public import ButterflyQueues.RoutedFifoRecursion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
namespace ButterflyQueues.RoutedFifo
/-! FIFO recursion needs finite backward suprema. Divergence of net input
to negative infinity is a sufficient way to establish those bounds, but is
not necessary as an additional premise of the recursion theorem. -/
theorem start_recursion_of_bounded (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hBound : ∀ j, BddAbove (Set.range (Loynes.pastSum (increment arrival marks port) j))) (i : ℤ) :
    arrival (i + 1) + waiting arrival marks port (i + 1) =
      max (arrival (i + 1)) (arrival i + waiting arrival marks port i + work marks port i) := by
  unfold waiting
  rw [Loynes.backwardWorkload_recursion _ _
    (hBound i)
    (hBound (i + 1)), add_max, add_zero]
  congr 1
  unfold increment
  ring


theorem start_after_selected_of_bounded (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hMono : Monotone arrival) (hBound : ∀ j, BddAbove (Set.range (Loynes.pastSum (increment arrival marks port) j))) (i : ℤ)
    (hMark : marks i = port) (n : ℕ)
    (hGap : ∀ k : ℤ, i < k → k < i + 1 + (n : ℤ) → marks k ≠ port) :
    arrival (i + 1 + (n : ℤ)) + waiting arrival marks port (i + 1 + (n : ℤ)) =
      max (arrival (i + 1 + (n : ℤ))) (departure arrival marks port i) := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [start_recursion_of_bounded arrival marks port hBound]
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
      rw [hIndex, start_recursion_of_bounded arrival marks port hBound, hWork, add_zero, hEarlier,
        ← max_assoc, max_eq_left (hMono (by omega))]

/-- Selecting one port from the aggregate-work construction gives exactly
the ordinary unit FIFO recurrence on that port's own arrival subsequence. -/
theorem selectedDeparture_recursion_of_bounded (arrival : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hMono : Monotone arrival) (hBound : ∀ j, BddAbove (Set.range (Loynes.pastSum (increment arrival marks port) j)))
    (hRec : BilateralSelection.Recurs marks port) (i : ℤ) :
    selectedDeparture arrival marks port (i + 1) =
      max (arrival (BilateralSelection.index marks port (i + 1)))
        (selectedDeparture arrival marks port i) + 1 := by
  let a := BilateralSelection.index marks port i
  let b := BilateralSelection.index marks port (i + 1)
  have hAB : a < b := (BilateralSelection.index_strictMono marks port hRec) (by omega)
  let n := (b - a - 1).toNat
  have hIndex : a + 1 + (n : ℤ) = b := by dsimp [n]; omega
  have hStart := start_after_selected_of_bounded arrival marks port hMono hBound a
    (BilateralSelection.index_mem marks port hRec i) n (by
      intro k hk hk'
      exact no_mark_between_selected marks port hRec i k hk (by omega))
  rw [hIndex] at hStart
  change arrival b + waiting arrival marks port b + 1 =
    max (arrival b) (departure arrival marks port a) + 1
  rw [hStart]


end ButterflyQueues.RoutedFifo
