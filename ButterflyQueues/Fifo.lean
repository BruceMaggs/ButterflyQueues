module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Unit-service FIFO departure times and arrival monotonicity

The queue is initially empty, with the server available at time zero.
-/

public section

namespace ButterflyQueues

/-- Departure times for unit service, with the server available at time zero.
For the queue interpretation, arrivals are nonnegative and ordered. -/
def fifoDeparture (arrival : ℕ → ℝ) : ℕ → ℝ
  | 0 => max (arrival 0) 0 + 1
  | n + 1 => max (arrival (n + 1)) (fifoDeparture arrival n) + 1

/-- Export the initial FIFO recurrence equation. -/
@[simp] theorem fifoDeparture_zero (arrival : ℕ → ℝ) :
    fifoDeparture arrival 0 = max (arrival 0) 0 + 1 := by
  rfl

/-- Export the successor FIFO recurrence equation. -/
@[simp] theorem fifoDeparture_succ (arrival : ℕ → ℝ) (n : ℕ) :
    fifoDeparture arrival (n + 1) = max (arrival (n + 1)) (fifoDeparture arrival n) + 1 := by
  rfl

/-- Advancing arrivals cannot delay FIFO departures. -/
theorem fifoDeparture_mono
    (early late : ℕ → ℝ)
    (h : ∀ n, early n ≤ late n) :
    ∀ n, fifoDeparture early n ≤ fifoDeparture late n := by
  intro n
  induction n with
  | zero =>
      simp only [fifoDeparture]
      exact add_le_add (max_le_max (h 0) le_rfl) le_rfl
  | succ n ih =>
      simp only [fifoDeparture]
      exact add_le_add (max_le_max (h (n + 1)) ih) le_rfl

/-- Real times with top denoting an event that never occurs. -/
abbrev ArrivalTime := WithTop ℝ

/-- Unit-service FIFO, allowing finite streams padded with top.
The server is initially empty and available at time zero. -/
def fifoDepartureTime (arrival : ℕ → ArrivalTime) : ℕ → ArrivalTime
  | 0 => max (arrival 0) 0 + 1
  | n + 1 => max (arrival (n + 1)) (fifoDepartureTime arrival n) + 1

/-- The first FIFO departure equation, also for top-padded streams. -/
@[simp] theorem fifoDepartureTime_zero (arrival : ℕ → ArrivalTime) :
    fifoDepartureTime arrival 0 = max (arrival 0) 0 + 1 := by
  rfl

/-- The successor FIFO departure equation, also for top-padded streams. -/
@[simp] theorem fifoDepartureTime_succ (arrival : ℕ → ArrivalTime) (n : ℕ) :
    fifoDepartureTime arrival (n + 1) =
      max (arrival (n + 1)) (fifoDepartureTime arrival n) + 1 := by
  rfl

/-- A FIFO departure depends only on the arrival prefix through that rank. -/
theorem fifoDepartureTime_congr_prefix (left right : ℕ → ArrivalTime) (n : ℕ)
    (h : ∀ j, j ≤ n → left j = right j) :
    fifoDepartureTime left n = fifoDepartureTime right n := by
  induction n with
  | zero => simp only [fifoDepartureTime_zero, h 0 le_rfl]
  | succ n ih =>
      rw [fifoDepartureTime_succ, fifoDepartureTime_succ, h (n + 1) le_rfl]
      rw [ih (fun j hj => h j (Nat.le_succ_of_le hj))]

/-- FIFO monotonicity including ports with finite or empty arrival streams. -/
theorem fifoDepartureTime_mono (early late : ℕ → ArrivalTime)
    (h : ∀ n, early n ≤ late n) :
    ∀ n, fifoDepartureTime early n ≤ fifoDepartureTime late n := by
  intro n
  induction n with
  | zero =>
      exact add_le_add (max_le_max (h 0) le_rfl) le_rfl
  | succ n ih =>
      exact add_le_add (max_le_max (h (n + 1)) ih) le_rfl

/-- FIFO departures are chronologically ordered, even for an arbitrary input
sequence; ordered input is required for the physical queue interpretation. -/
theorem fifoDepartureTime_monotone (arrival : ℕ → ArrivalTime) :
    Monotone (fifoDepartureTime arrival) := by
  apply monotone_nat_of_le_succ
  intro n
  change fifoDepartureTime arrival n ≤
    max (arrival (n + 1)) (fifoDepartureTime arrival n) + 1
  exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

/-- On finite real arrival times the padded recurrence agrees with the original
real-valued FIFO recurrence. -/
theorem fifoDepartureTime_coe (arrival : ℕ → ℝ) (n : ℕ) :
    fifoDepartureTime (fun i => (arrival i : ArrivalTime)) n =
      (fifoDeparture arrival n : ArrivalTime) := by
  induction n with
  | zero => simp [fifoDepartureTime, fifoDeparture]
  | succ n ih => simp [fifoDepartureTime, fifoDeparture, ih]

/-- A unit-capacity queue starting empty cannot complete n+1 unit jobs
before time n+1, regardless of their release times. -/
theorem fifoDepartureTime_rank_lower (arrival : ℕ → ArrivalTime) (n : ℕ) :
    (((n : ℝ) + 1 : ℝ) : ArrivalTime) ≤ fifoDepartureTime arrival n := by
  induction n with
  | zero =>
      simpa only [Nat.cast_zero, zero_add, WithTop.coe_one, fifoDepartureTime_zero,
        zero_add] using
        (add_le_add (le_max_right (arrival 0) (0 : ArrivalTime))
          (le_rfl : (1 : ArrivalTime) ≤ 1))
  | succ n ih =>
      have h := add_le_add
        (ih.trans (le_max_right (arrival (n + 1)) (fifoDepartureTime arrival n)))
        (le_rfl : (1 : ArrivalTime) ≤ 1)
      simpa only [fifoDepartureTime_succ, Nat.cast_add, Nat.cast_one,
        WithTop.coe_add, WithTop.coe_one] using h

end ButterflyQueues
