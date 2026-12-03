module

public import Mathlib.Basic.Real.Basic

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Merging arrival streams

`mergeArrivals` gives the ordered merge of two nondecreasing arrival streams.
Its max/min recurrence makes monotonicity transparent. The theorem
`mergeArrivals_step` verifies that this recurrence is the usual chronological
merge: emit the smaller head and then merge the remaining streams. Ties consume
one event at a time, so simultaneous arrivals retain their multiplicities.

All results hold in any linear order, including extended times with a top value
for padding finite streams. No independence or probabilistic assumptions enter.
-/

public section

namespace ButterflyQueues

variable {Time : Type*} [LinearOrder Time]

/-- Remove the first event from an arrival stream. -/
def arrivalTail (arrival : ℕ → Time) : ℕ → Time :=
  fun n => arrival (n + 1)

/-- The zero-indexed ordered merge, expressed using minima and maxima.
The chronological interpretation is proved in `mergeArrivals_step` below. -/
def mergeArrivals (left right : ℕ → Time) : ℕ → Time
  | 0 => min (left 0) (right 0)
  | n + 1 => max (mergeArrivals (arrivalTail left) right n)
      (mergeArrivals left (arrivalTail right) n)

omit [LinearOrder Time] in
@[simp] theorem arrivalTail_apply (arrival : ℕ → Time) (n : ℕ) :
    arrivalTail arrival n = arrival (n + 1) := by rfl

@[simp] theorem mergeArrivals_succ (left right : ℕ → Time) (n : ℕ) :
    mergeArrivals left right (n + 1) =
      max (mergeArrivals (arrivalTail left) right n)
        (mergeArrivals left (arrivalTail right) n) := by rfl

/-- Advancing both input streams advances every merged arrival. -/
theorem mergeArrivals_mono
    (earlyLeft earlyRight lateLeft lateRight : ℕ → Time)
    (hLeft : ∀ n, earlyLeft n ≤ lateLeft n)
    (hRight : ∀ n, earlyRight n ≤ lateRight n) :
    ∀ n, mergeArrivals earlyLeft earlyRight n ≤
      mergeArrivals lateLeft lateRight n := by
  intro n
  induction n generalizing earlyLeft earlyRight lateLeft lateRight with
  | zero =>
      exact min_le_min (hLeft 0) (hRight 0)
  | succ n ih =>
      exact max_le_max
        (ih (arrivalTail earlyLeft) earlyRight (arrivalTail lateLeft) lateRight
          (fun i => hLeft (i + 1)) hRight)
        (ih earlyLeft (arrivalTail earlyRight) lateLeft (arrivalTail lateRight)
          hLeft (fun i => hRight (i + 1)))

/-- Interchanging the input ports does not change the merged times. -/
theorem mergeArrivals_comm (left right : ℕ → Time) (n : ℕ) :
    mergeArrivals left right n = mergeArrivals right left n := by
  induction n generalizing left right with
  | zero => exact min_comm _ _
  | succ n ih =>
      change max (mergeArrivals (arrivalTail left) right n)
          (mergeArrivals left (arrivalTail right) n) =
        max (mergeArrivals (arrivalTail right) left n)
          (mergeArrivals right (arrivalTail left) n)
      calc
        _ = max (mergeArrivals right (arrivalTail left) n)
            (mergeArrivals (arrivalTail right) left n) :=
          congrArg₂ max (ih _ _) (ih _ _)
        _ = _ := max_comm _ _

private theorem arrivalTail_monotone (arrival : ℕ → Time)
    (h : Monotone arrival) : Monotone (arrivalTail arrival) := by
  intro i j hij
  exact h (Nat.add_le_add_right hij 1)

/-- If the left head comes first, dropping it yields a later merged stream
than dropping the right head. This proves the chronological merge recurrence. -/
private theorem mergeArrivals_drop_compare
    (left right : ℕ → Time) (hLeft : Monotone left)
    (hRight : Monotone right) (hHead : left 0 ≤ right 0) (n : ℕ) :
    mergeArrivals left (arrivalTail right) n ≤
      mergeArrivals (arrivalTail left) right n := by
  induction n generalizing right with
  | zero =>
      exact (min_le_left _ _).trans
        (le_min (hLeft (Nat.zero_le 1)) hHead)
  | succ n ih =>
      change max (mergeArrivals (arrivalTail left) (arrivalTail right) n)
          (mergeArrivals left (arrivalTail (arrivalTail right)) n) ≤
        max (mergeArrivals (arrivalTail (arrivalTail left)) right n)
          (mergeArrivals (arrivalTail left) (arrivalTail right) n)
      have h := ih (arrivalTail right) (arrivalTail_monotone right hRight)
        (hHead.trans (hRight (Nat.zero_le 1)))
      exact max_le (le_max_right _ _) (h.trans (le_max_right _ _))

/-- The first merged arrival is the earlier input head. -/
@[simp] theorem mergeArrivals_zero (left right : ℕ → Time) :
    mergeArrivals left right 0 = min (left 0) (right 0) := by
  rfl

/-- After emitting a left head, continue with the left tail. Ties go left. -/
theorem mergeArrivals_step_left (left right : ℕ → Time)
    (hLeft : Monotone left) (hRight : Monotone right)
    (hHead : left 0 ≤ right 0) (n : ℕ) :
    mergeArrivals left right (n + 1) =
      mergeArrivals (arrivalTail left) right n := by
  exact max_eq_left (mergeArrivals_drop_compare left right hLeft hRight hHead n)

/-- The usual chronological merge recurrence for nondecreasing streams.
The minimum head is emitted at index zero. Each later index is obtained by
consuming that head, choosing the left stream when the two heads coincide. -/
theorem mergeArrivals_step (left right : ℕ → Time)
    (hLeft : Monotone left) (hRight : Monotone right) (n : ℕ) :
    mergeArrivals left right (n + 1) =
      if left 0 ≤ right 0 then mergeArrivals (arrivalTail left) right n
      else mergeArrivals left (arrivalTail right) n := by
  split_ifs with hHead
  · exact mergeArrivals_step_left left right hLeft hRight hHead n
  · calc
      _ = mergeArrivals right left (n + 1) := mergeArrivals_comm _ _ _
      _ = mergeArrivals (arrivalTail right) left n :=
        mergeArrivals_step_left right left hRight hLeft (le_of_not_ge hHead) n
      _ = _ := mergeArrivals_comm _ _ _

/-- Merging nondecreasing streams produces a nondecreasing stream. -/
theorem mergeArrivals_monotone (left right : ℕ → Time)
    (hLeft : Monotone left) (_hRight : Monotone right) :
    Monotone (mergeArrivals left right) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := mergeArrivals_mono left right (arrivalTail left) right
    (fun i => hLeft (Nat.le_succ i)) (fun _ => le_rfl) n
  exact h.trans (le_max_left _ _)

end ButterflyQueues
