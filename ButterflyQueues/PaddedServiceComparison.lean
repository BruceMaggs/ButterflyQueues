module

public import ButterflyQueues.ServiceComparison

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Service comparison for finite or infinite arrival streams

Extend the unit-work service comparison to streams padded with top. An absent
arrival or completion occurs at top. Distinctness is required only among actual
finite completions. The capacity-counting argument uses only a finite completion
prefix, so no port is assumed to have infinitely many arrivals or departures.
-/

public section

open scoped BigOperators

namespace ButterflyQueues

/-- Feasible unit-capacity service with top denoting absent events. -/
structure UnitServiceTraceTime (arrival : ℕ → ArrivalTime) where
  service : ℕ → ℝ → ℝ
  departure : ℕ → ArrivalTime
  packet : ℕ → ℕ
  distinct : ∀ i j, departure i ≠ ⊤ → departure j ≠ ⊤ → packet i = packet j → i = j
  departure_monotone : Monotone departure
  service_monotone : ∀ i, Monotone (service i)
  service_nonneg : ∀ i t, 0 ≤ service i t
  service_le_one : ∀ i t, service i t ≤ 1
  before_arrival : ∀ i (t : ℝ), (t : ArrivalTime) ≤ arrival i → service i t = 0
  completion : ∀ k (t : ℝ), departure k ≤ (t : ArrivalTime) → service (packet k) t = 1
  capacity : ∀ (jobs : Finset ℕ) (s t : ℝ), 0 ≤ s → s ≤ t →
    (∑ i ∈ jobs, (service i t - service i s)) ≤ t - s

namespace UnitServiceTraceTime

/-- A finite completion deadline forces the corresponding arrival prefix to
be finite, with enough time for all work released at or after each prefix index. -/
theorem release_bound {arrival : ℕ → ArrivalTime} (trace : UnitServiceTraceTime arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i)
    (n j : ℕ) (hj : j ≤ n) (t : ℝ) (hDeparture : trace.departure n ≤ (t : ArrivalTime)) :
    ∃ s : ℝ, (s : ArrivalTime) = arrival j ∧
      s + ((n : ℝ) + 1 - j) ≤ t := by
  classical
  let completed : Finset ℕ := (Finset.range (n + 1)).image trace.packet
  let jobs := completed \ Finset.range j
  have hFinite : ∀ k ∈ Finset.range (n + 1), trace.departure k ≠ ⊤ := by
    intro k hk
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      ((trace.departure_monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
        hDeparture)
  have hCompleted : completed.card = n + 1 := by
    have hInjective : Set.InjOn trace.packet (Finset.range (n + 1)) := by
      intro a ha b hb hab
      exact trace.distinct a b (hFinite a ha) (hFinite b hb) hab
    simp only [completed, Finset.card_image_of_injOn hInjective, Finset.card_range]
  have hCard : n + 1 - j ≤ jobs.card := by
    simpa only [Finset.card_range, hCompleted] using
      (Finset.le_card_sdiff (Finset.range j) completed)
  have hDone : ∀ i ∈ jobs, trace.service i t = 1 := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hi).1
    exact trace.completion k t
      ((trace.departure_monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).trans
        hDeparture)
  have hIndex : ∀ i ∈ jobs, j ≤ i := by
    intro i hi
    have hNot := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_range] at hNot
    omega
  have hTime : arrival j ≤ (t : ArrivalTime) := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < jobs.card by omega)
    by_contra hNot
    have hZero := trace.before_arrival i t
      ((le_of_not_ge hNot).trans (hArrival (hIndex i hi)))
    have := hDone i hi
    linarith
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top hTime)
  have hRealTime : s ≤ t := WithTop.coe_le_coe.mp (hs.le.trans hTime)
  have hRealNonneg : 0 ≤ s := by
    have h0 := hNonneg j
    rw [← hs] at h0
    exact WithTop.coe_le_coe.mp h0
  have hBefore : ∀ i ∈ jobs, trace.service i s = 0 := by
    intro i hi
    exact trace.before_arrival i s (hs.le.trans (hArrival (hIndex i hi)))
  have hWork : (jobs.card : ℝ) ≤ t - s := by
    calc
      (jobs.card : ℝ) = ∑ _i ∈ jobs, (1 : ℝ) := by simp
      _ = ∑ i ∈ jobs, (trace.service i t - trace.service i s) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hDone i hi, hBefore i hi, sub_zero]
      _ ≤ t - s := trace.capacity jobs s t hRealNonneg hRealTime
  have hCardReal : (n : ℝ) + 1 - j ≤ (jobs.card : ℝ) := by
    have hCast := (Nat.cast_le (α := ℝ)).2 hCard
    simpa only [Nat.cast_sub (show j ≤ n + 1 by omega), Nat.cast_add, Nat.cast_one]
      using hCast
  exact ⟨s, hs, by linarith⟩

/-- FIFO departure dominance, including finite or empty queues. -/
theorem fifoDepartureTime_le {arrival : ℕ → ArrivalTime}
    (trace : UnitServiceTraceTime arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i) (n : ℕ) :
    fifoDepartureTime arrival n ≤ trace.departure n := by
  classical
  by_cases hTop : trace.departure n = ⊤
  · rw [hTop]
    exact le_top
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hTop
  have hDeadline : trace.departure n ≤ (t : ArrivalTime) := ht.symm.le
  let realArrival := fun i => (arrival i).untopD 0
  have hPrefix : ∀ j, j ≤ n → (realArrival j : ArrivalTime) = arrival j := by
    intro j hj
    obtain ⟨s, hs, _⟩ := trace.release_bound hArrival hNonneg n j hj t hDeadline
    simp only [realArrival, ← hs, WithTop.untopD_coe]
  have hBound : ∀ j, j ≤ n →
      max (realArrival j) 0 + ((n : ℝ) + 1 - j) ≤ t := by
    intro j hj
    obtain ⟨s, hs, hWork⟩ := trace.release_bound hArrival hNonneg n j hj t hDeadline
    have hReal : realArrival j = s := by simp only [realArrival, ← hs, WithTop.untopD_coe]
    have h0 : 0 ≤ s := by
      have h0 := hNonneg j
      rw [← hs] at h0
      exact WithTop.coe_le_coe.mp h0
    simpa only [hReal, max_eq_left h0] using hWork
  rw [← ht]
  calc
    fifoDepartureTime arrival n =
        fifoDepartureTime (fun i => (realArrival i : ArrivalTime)) n :=
      fifoDepartureTime_congr_prefix _ _ n (fun j hj => (hPrefix j hj).symm)
    _ = (fifoDeparture realArrival n : ArrivalTime) := fifoDepartureTime_coe realArrival n
    _ ≤ (t : ArrivalTime) :=
      WithTop.coe_le_coe.mpr (fifoDeparture_le_deadline realArrival n t hBound)

/-- Full capacity is used on every interval where the queue remains nonempty. -/
def WorkConserving {arrival : ℕ → ArrivalTime} (trace : UnitServiceTraceTime arrival) : Prop :=
  ∀ (s t : ℝ) (jobs : Finset ℕ), 0 ≤ s → s ≤ t →
    (∀ u, s < u → u < t → ∃ i, arrival i ≤ (u : ArrivalTime) ∧ trace.service i u < 1) →
    (∀ i, arrival i ≤ (t : ArrivalTime) → i ∈ jobs) →
    (∑ i ∈ jobs, (trace.service i t - trace.service i s)) = t - s

end UnitServiceTraceTime

/-- Egalitarian, work-conserving PS with optional finite event streams.
Absent arrivals receive no service. The comparison inequality is not a field. -/
structure ProcessorSharingTraceTime (arrival : ℕ → ArrivalTime)
    extends UnitServiceTraceTime arrival where
  locally_finite : ∀ t : ℝ, {i | arrival i ≤ (t : ArrivalTime)}.Finite
  virtualTime : ℝ → ℝ
  virtualTime_monotone : Monotone virtualTime
  service_eq : ∀ i t, service i t = if arrival i = ⊤ then 0 else
    min 1 (max 0 (virtualTime t - virtualTime ((arrival i).untopD 0)))
  completion_exact : ∀ k, departure k ≠ ⊤ →
    ∀ t : ℝ, service (packet k) t = 1 ↔ departure k ≤ (t : ArrivalTime)
  all_packets_complete : ∀ i, arrival i ≠ ⊤ →
    ∃ k, departure k ≠ ⊤ ∧ packet k = i
  work_conserving : toUnitServiceTraceTime.WorkConserving

namespace ProcessorSharingTraceTime

/-- The single-queue PS comparison in the time type used by the network. -/
theorem fifoDepartureTime_le {arrival : ℕ → ArrivalTime}
    (ps : ProcessorSharingTraceTime arrival)
    (hArrival : Monotone arrival) (hNonneg : ∀ i, 0 ≤ arrival i) (n : ℕ) :
    fifoDepartureTime arrival n ≤ ps.departure n := by
  exact ps.toUnitServiceTraceTime.fifoDepartureTime_le hArrival hNonneg n

end ProcessorSharingTraceTime
end ButterflyQueues
