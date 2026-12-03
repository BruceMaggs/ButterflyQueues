module

public import ButterflyQueues.Fifo
public import ButterflyQueues.Routing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# FIFO versus processor-sharing departures for unit-work packets

We prove a stronger deterministic fact: FIFO completes the nth unit-work
packet no later than any feasible unit-capacity service trace. The competing
trace may complete packet identities in a different order, may preempt, and
may idle. Thus processor sharing is a special case, with no stochastic input
assumptions. Both queues start empty at time zero.

Cumulative service, release constraints, completion accounting, and interval
capacity are explicit. The bound is derived from them, rather than assumed as
a property of PS departures. Constructing a PS trace from arrivals, and a
stationary PS process, are separate later tasks.
-/

public section

open scoped BigOperators

namespace ButterflyQueues

/-- A physically feasible unit-capacity service trace for unit-work packets.
`packet k` is the arrival identity of the kth completed packet. It need not
be k. Service is cumulative, nonnegative, capped at unit work, and cannot be
given before arrival. Interval capacity holds for every finite set of packets. -/
structure UnitServiceTrace (arrival : ℕ → ℝ) where
  service : ℕ → ℝ → ℝ
  departure : ℕ → ℝ
  packet : ℕ → ℕ
  distinct : Function.Injective packet
  departure_monotone : Monotone departure
  service_monotone : ∀ i, Monotone (service i)
  service_nonneg : ∀ i t, 0 ≤ service i t
  service_le_one : ∀ i t, service i t ≤ 1
  before_arrival : ∀ i t, t ≤ arrival i → service i t = 0
  completion : ∀ k, service (packet k) (departure k) = 1
  capacity : ∀ (jobs : Finset ℕ) (s t : ℝ), 0 ≤ s → s ≤ t →
    (∑ i ∈ jobs, (service i t - service i s)) ≤ t - s

/-- FIFO meets a deadline whenever there is enough time after each release
for all the remaining unit jobs in the prefix. -/
theorem fifoDeparture_le_deadline (arrival : ℕ → ℝ) (n : ℕ) (deadline : ℝ)
    (h : ∀ j, j ≤ n → max (arrival j) 0 + ((n : ℝ) + 1 - j) ≤ deadline) :
    fifoDeparture arrival n ≤ deadline := by
  induction n generalizing deadline with
  | zero =>
      simpa only [fifoDeparture_zero, Nat.cast_zero, sub_zero, zero_add] using h 0 (Nat.zero_le 0)
  | succ n ih =>
      have hPrevious : ∀ j, j ≤ n →
          max (arrival j) 0 + ((n : ℝ) + 1 - j) ≤ deadline - 1 := by
        intro j hj
        have hjBound := h j (Nat.le_succ_of_le hj)
        simp only [Nat.cast_add, Nat.cast_one] at hjBound
        linarith
      have hDeparture := ih (deadline - 1) hPrevious
      have hArrival := h (n + 1) le_rfl
      simp only [Nat.cast_add, Nat.cast_one] at hArrival
      have hHead : arrival (n + 1) ≤ deadline - 1 := by
        have := le_max_left (arrival (n + 1)) (0 : ℝ)
        linarith
      have hMax := max_le hHead hDeparture
      rw [fifoDeparture_succ]
      linarith

namespace UnitServiceTrace

/-- By completion n, at least n+1-j distinct completed jobs arrived no earlier
than arrival j. Their unit work must fit between arrival j and completion n. -/
theorem release_bound {arrival : ℕ → ℝ} (trace : UnitServiceTrace arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i)
    (n j : ℕ) (hj : j ≤ n) :
    arrival j + ((n : ℝ) + 1 - j) ≤ trace.departure n := by
  classical
  let completed : Finset ℕ := (Finset.range (n + 1)).image trace.packet
  let jobs := completed \ Finset.range j
  have hCompleted : completed.card = n + 1 := by
    simp only [completed, Finset.card_image_of_injective _ trace.distinct, Finset.card_range]
  have hCard : n + 1 - j ≤ jobs.card := by
    simpa only [Finset.card_range, hCompleted] using
      (Finset.le_card_sdiff (Finset.range j) completed)
  have hDone : ∀ i ∈ jobs, 1 ≤ trace.service i (trace.departure n) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hi).1
    calc
      (1 : ℝ) = trace.service (trace.packet k) (trace.departure k) :=
        (trace.completion k).symm
      _ ≤ trace.service (trace.packet k) (trace.departure n) :=
        trace.service_monotone _
          (trace.departure_monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hIndex : ∀ i ∈ jobs, j ≤ i := by
    intro i hi
    have hNot := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_range] at hNot
    omega
  have hBefore : ∀ i ∈ jobs, trace.service i (arrival j) = 0 := by
    intro i hi
    exact trace.before_arrival i (arrival j) (hArrival (hIndex i hi))
  have hTime : arrival j ≤ trace.departure n := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < jobs.card by omega)
    by_contra hNot
    have hZero := trace.before_arrival i (trace.departure n)
      ((le_of_not_ge hNot).trans (hArrival (hIndex i hi)))
    have := hDone i hi
    linarith
  have hWork : (jobs.card : ℝ) ≤ trace.departure n - arrival j := by
    calc
      (jobs.card : ℝ) = ∑ _i ∈ jobs, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ jobs, (trace.service i (trace.departure n) -
          trace.service i (arrival j)) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [hBefore i hi, sub_zero] using hDone i hi
      _ ≤ trace.departure n - arrival j :=
        trace.capacity jobs (arrival j) (trace.departure n) (hNonneg j) hTime
  have hCardReal : (n : ℝ) + 1 - j ≤ (jobs.card : ℝ) := by
    have hCast := (Nat.cast_le (α := ℝ)).2 hCard
    simpa only [Nat.cast_sub (show j ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
      using hCast
  linarith

/-- FIFO dominates the ordered completion times of every feasible unit-work,
unit-capacity schedule. Packet identities may differ between completions. -/
theorem fifoDeparture_le {arrival : ℕ → ℝ} (trace : UnitServiceTrace arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i) (n : ℕ) :
    fifoDeparture arrival n ≤ trace.departure n := by
  apply fifoDeparture_le_deadline
  intro j hj
  simpa only [max_eq_left (hNonneg j)] using trace.release_bound hArrival hNonneg n j hj

end UnitServiceTrace

/-- A service trace is work conserving if every interval on which the queue
stays nonempty uses its full capacity. `jobs` contains all packets arrived by
the interval endpoint, so its service sum accounts for all work on the interval.
Local finiteness in `ProcessorSharingTrace` ensures such finite sets exist. -/
def UnitServiceTrace.WorkConserving {arrival : ℕ → ℝ}
    (trace : UnitServiceTrace arrival) : Prop :=
  ∀ (s t : ℝ) (jobs : Finset ℕ), 0 ≤ s → s ≤ t →
    (∀ u, s < u → u < t → ∃ i, arrival i ≤ u ∧ trace.service i u < 1) →
    (∀ i, arrival i ≤ t → i ∈ jobs) →
    (∑ i ∈ jobs, (trace.service i t - trace.service i s)) = t - s

/-- A deterministic, work-conserving, egalitarian PS trace for unit-work jobs.
All unfinished jobs earn the same virtual service increment. Clipping that
increment to [0,1] gives each job's cumulative service. Together with full
capacity use when busy, this expresses processor sharing without assuming any
FIFO comparison. Actual completion times are the first times unit work is met.

This is a trace specification: constructing such a trace from an arrival
process, or proving its stationary law, is not part of this comparison theorem. -/
structure ProcessorSharingTrace (arrival : ℕ → ℝ) extends UnitServiceTrace arrival where
  locally_finite : ∀ t, {i | arrival i ≤ t}.Finite
  virtualTime : ℝ → ℝ
  virtualTime_monotone : Monotone virtualTime
  service_eq : ∀ i t, service i t = min 1 (max 0 (virtualTime t - virtualTime (arrival i)))
  completion_exact : ∀ k t, service (packet k) t = 1 ↔ departure k ≤ t
  all_packets_complete : Function.Surjective packet
  work_conserving : toUnitServiceTrace.WorkConserving

namespace ProcessorSharingTrace

/-- Single-queue FIFO versus PS comparison, by departure rank rather than by
packet identity. Arrivals are ordered and nonnegative; service starts empty. -/
theorem fifoDeparture_le {arrival : ℕ → ℝ} (ps : ProcessorSharingTrace arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i) (n : ℕ) :
    fifoDeparture arrival n ≤ ps.departure n := by
  exact ps.toUnitServiceTrace.fifoDeparture_le hArrival hNonneg n

/-- Any common selection of completion ranks preserves the FIFO/PS comparison.
No assumption identifies the actual packets departing at those ranks. -/
theorem selectedDeparture_le {arrival : ℕ → ℝ} (ps : ProcessorSharingTrace arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i)
    {I : Type*} (index : I → ℕ) :
    ∀ i, selectDepartures index (fifoDeparture arrival) i ≤
      selectDepartures index ps.departure i := by
  exact selectDepartures_mono index _ _ (ps.fifoDeparture_le hArrival hNonneg)

end ProcessorSharingTrace

end ButterflyQueues
