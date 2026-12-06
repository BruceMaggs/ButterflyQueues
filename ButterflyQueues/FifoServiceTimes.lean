module
public import ButterflyQueues.Fifo
public import Mathlib.Data.NNReal.Basic
set_option linter.style.header false
@[expose] public section
open scoped NNReal

namespace ButterflyQueues.FifoServiceTimes

/-! Constant nonnegative service, including zero. `⊤` pads absent arrivals.
All recurrences describe queues initially empty and available at time zero. -/

def departure (service : ℝ≥0) (arrival : ℕ → ArrivalTime) : ℕ → ArrivalTime
  | 0 => max (arrival 0) 0 + ((service : ℝ) : ArrivalTime)
  | n + 1 => max (arrival (n + 1)) (departure service arrival n) +
      ((service : ℝ) : ArrivalTime)

theorem mono (s t : ℝ≥0) (hst : s ≤ t) (early late : ℕ → ArrivalTime)
    (h : ∀ n, early n ≤ late n) :
    ∀ n, departure s early n ≤ departure t late n := by
  intro n
  have hst' : ((s : ℝ) : ArrivalTime) ≤ ((t : ℝ) : ArrivalTime) := by
    exact WithTop.coe_le_coe.mpr hst
  induction n with
  | zero => exact add_le_add (max_le_max (h 0) le_rfl) hst'
  | succ n ih => exact add_le_add (max_le_max (h (n + 1)) ih) hst'

theorem monotone (service : ℝ≥0) (arrival : ℕ → ArrivalTime) :
    Monotone (departure service arrival) := by
  apply monotone_nat_of_le_succ
  intro n
  change departure service arrival n ≤
    max (arrival (n + 1)) (departure service arrival n) + _
  apply (le_max_right _ _).trans
  exact le_add_of_nonneg_right (WithTop.coe_le_coe.mpr service.coe_nonneg)

theorem nonneg (service : ℝ≥0) (arrival : ℕ → ArrivalTime) (n : ℕ) :
    0 ≤ departure service arrival n := by
  have hs : (0 : ArrivalTime) ≤ ((service : ℝ) : ArrivalTime) := by
    exact WithTop.coe_le_coe.mpr service.coe_nonneg
  induction n with
  | zero => exact add_nonneg (le_max_right _ _) hs
  | succ n ih => exact add_nonneg (ih.trans (le_max_right _ _)) hs

@[simp] theorem unit_eq (arrival : ℕ → ArrivalTime) (n : ℕ) :
    departure 1 arrival n = fifoDepartureTime arrival n := by
  induction n with
  | zero => simp [departure, fifoDepartureTime_zero]
  | succ n ih => simp [departure, fifoDepartureTime_succ, ih]

/-- A chronological, nonnegative stream crosses a zero-service queue
at exactly its arrival times, including ties and absent events. -/
@[simp] theorem zero_eq (arrival : ℕ → ArrivalTime) (hOrder : Monotone arrival)
    (hStart : 0 ≤ arrival 0) (n : ℕ) : departure 0 arrival n = arrival n := by
  induction n with
  | zero => simp [departure, max_eq_left hStart]
  | succ n ih => simp [departure, ih, max_eq_left (hOrder (Nat.le_succ n))]

/-- Packets in the queue, including the packet in service, use the
interval `[arrival, departure)`. Zero-duration transfers are never counted. -/
def present (service : ℝ≥0) (arrival : ℕ → ArrivalTime) (time : ℝ) : Set ℕ :=
  {n | arrival n ≤ (time : ArrivalTime) ∧ (time : ArrivalTime) < departure service arrival n}

theorem zero_present (arrival : ℕ → ArrivalTime) (hOrder : Monotone arrival)
    (hStart : 0 ≤ arrival 0) (time : ℝ) : present 0 arrival time = ∅ := by
  ext n
  simp only [present, Set.mem_ofPred_eq, zero_eq arrival hOrder hStart,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h => not_lt_of_ge h

end ButterflyQueues.FifoServiceTimes
