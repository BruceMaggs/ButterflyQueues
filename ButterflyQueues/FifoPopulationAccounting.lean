module
public import ButterflyQueues.QueueStateCoupling
public import ButterflyQueues.LCFSPhysicalPopulation
public import ButterflyQueues.PacketCountAccounting
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.FifoPopulationAccounting
open FifoInitialState

def countOfWork (work : ENNReal) : ENNReal := (⌈work.toReal⌉₊ : ENNReal)

theorem measurable_countOfWork : Measurable countOfWork :=
  (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
    (Nat.measurable_ceil.comp ENNReal.measurable_toReal)

def count (arrival : ℕ → ℝ) (t : ℝ) (N : ℕ) : ℕ :=
  ((List.range N).filter (fun j => decide (t < departure arrival 0 j))).length

theorem count_succ (arrival : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    count arrival t (N + 1) = count arrival t N + if t < departure arrival 0 N then 1 else 0 := by
  by_cases h : t < departure arrival 0 N <;>
    simp only [count, List.range_succ, List.filter_append, List.filter_cons, h, decide_true,
      decide_false, ite_true, Bool.false_eq_true, ite_false, List.filter_nil, List.length_append,
      List.length_cons, List.length_nil]

theorem prefix_recursion (arrival : ℕ → ℝ) (N : ℕ) :
    prefixClearance arrival 0 (N + 1) = max (arrival N) (prefixClearance arrival 0 N) + 1 := by
  cases N <;> rfl

/-- For an already arrived unit-job prefix, FIFO population is the
ceiling of its remaining work. The job in service is included. -/
theorem prefix_count (arrival : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (N : ℕ)
    (hArrived : ∀ j < N, arrival j ≤ t) :
    ⌈prefixClearance arrival 0 N - t⌉₊ = count arrival t N := by
  induction N with
  | zero =>
    change ⌈(0 : ℝ) - t⌉₊ = 0
    exact Nat.ceil_eq_zero.mpr (by linarith)
  | succ N ih =>
    have hPrev := ih (fun j hj => hArrived j (by omega))
    have hA := hArrived N (by omega)
    have hDN : departure arrival 0 N = max (arrival N) (prefixClearance arrival 0 N) + 1 :=
      prefix_recursion arrival N
    rw [count_succ, ← hPrev, prefix_recursion]
    by_cases hClear : prefixClearance arrival 0 N ≤ t
    · rw [Nat.ceil_eq_zero.mpr (sub_nonpos.mpr hClear), zero_add]
      have hD : max (arrival N) (prefixClearance arrival 0 N) + 1 ≤ t + 1 := by
        linarith [max_le hA hClear]
      by_cases hDone : departure arrival 0 N ≤ t
      · rw [ite_eq_right (not_lt.mpr hDone)]
        apply Nat.ceil_eq_zero.mpr
        rw [hDN] at hDone
        linarith
      · rw [ite_eq_left (lt_of_not_ge hDone)]
        rw [hDN] at hDone
        have hPos : 0 < ⌈max (arrival N) (prefixClearance arrival 0 N) + 1 - t⌉₊ :=
          Nat.ceil_pos.mpr (sub_pos.mpr (lt_of_not_ge hDone))
        have hLe : ⌈max (arrival N) (prefixClearance arrival 0 N) + 1 - t⌉₊ ≤ 1 :=
          Nat.ceil_le.mpr (by norm_num only [Nat.cast_one]; linarith)
        omega
    · have hGt : t < prefixClearance arrival 0 N := lt_of_not_ge hClear
      rw [max_eq_right (hA.trans hGt.le),
        show prefixClearance arrival 0 N + 1 - t = (prefixClearance arrival 0 N - t) + 1 by ring,
        Nat.ceil_add_one (sub_nonneg.mpr hGt.le)]
      have hD : t < departure arrival 0 N := by
        change t < prefixClearance arrival 0 (N + 1)
        rw [prefix_recursion, max_eq_right (hA.trans hGt.le)]
        linarith
      rw [ite_eq_left hD]

theorem prefix_nonneg (arrival : ℕ → ℝ) (N : ℕ) : 0 ≤ prefixClearance arrival 0 N := by
  cases N with
  | zero => rfl
  | succ N => exact TailCoupling.clearance_le_departure arrival 0 N

/-- The last already arrived job determines the full remaining work. -/
theorem workload_at_cut (arrival : ℕ → ℝ) (t : ℝ) (N : ℕ)
    (hArrived : ∀ j < N, arrival j ≤ t) (hFuture : ∀ j, N ≤ j → t < arrival j) :
    TailCoupling.queueWorkload arrival 0 t = ENNReal.ofReal (prefixClearance arrival 0 N - t) := by
  apply le_antisymm
  · apply max_le
    · exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (prefix_nonneg arrival N) t)
    · apply iSup_le
      intro j
      split_ifs with hj
      · have hjN : j < N := by by_contra h; exact not_lt_of_ge hj (hFuture j (by omega))
        have hN : 0 < N := by omega
        have hIndex : prefixClearance arrival 0 N = departure arrival 0 (N - 1) := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
          rfl
        rw [hIndex]
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
          (TailCoupling.departure_monotone arrival 0 (show j ≤ N - 1 by omega)) t)
      · exact bot_le
  · cases N with
    | zero => exact le_max_left _ _
    | succ N =>
      have h := le_iSup (fun j : ℕ => if arrival j ≤ t then
        ENNReal.ofReal (departure arrival 0 j - t) else 0) N
      rw [ite_eq_left (hArrived N (by omega))] at h
      exact h.trans (le_max_right _ _)

theorem ceil_ofReal (x : ℝ) : ⌈(ENNReal.ofReal x).toReal⌉₊ = ⌈x⌉₊ := by
  by_cases hx : 0 ≤ x
  · rw [ENNReal.toReal_ofReal hx]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx), ENNReal.toReal_zero,
      Nat.ceil_eq_zero.mpr (le_of_not_ge hx)]
    exact Nat.ceil_eq_zero.mpr le_rfl

def population (arrival : ℕ → ℝ) (t : ℝ) : ENNReal :=
  ∑' j : ℕ, if arrival j ≤ t ∧ t < departure arrival 0 j then 1 else 0

theorem population_at_cut (arrival : ℕ → ℝ) (t : ℝ) (N : ℕ)
    (hArrived : ∀ j < N, arrival j ≤ t) (hFuture : ∀ j, N ≤ j → t < arrival j) :
    population arrival t = (count arrival t N : ENNReal) := by
  classical
  unfold population
  rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by
    have hN : N ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    rw [ite_eq_right (fun hp => not_lt_of_ge hp.1 (hFuture j hN))])]
  have h : (∑ j ∈ Finset.range N, if arrival j ≤ t ∧ t < departure arrival 0 j then (1 : ENNReal) else 0) =
      ∑ j ∈ Finset.range N, if t < departure arrival 0 j then (1 : ENNReal) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hArrived j (Finset.mem_range.mp hj), true_and]
  rw [h, LCFSPhysicalPopulation.sum_range_indicator]
  rfl

/-- Exact physical FIFO occupation from the finite workload process,
at every nonnegative time, including arrival and departure boundaries. -/
theorem population_eq_ceil {arrival : ℕ → ℝ} (hMono : Monotone arrival)
    (hProper : Tendsto arrival atTop atTop) (t : ℝ) (ht : 0 ≤ t) :
    population arrival t = (⌈(TailCoupling.queueWorkload arrival 0 t).toReal⌉₊ : ENNReal) := by
  have hExists : ∃ N, t < arrival N := (hProper.eventually (eventually_gt_atTop t)).exists
  let N := Nat.find hExists
  have hArrived : ∀ j < N, arrival j ≤ t := fun j hj => le_of_not_gt (Nat.find_min hExists hj)
  have hFuture : ∀ j, N ≤ j → t < arrival j := fun j hj => (Nat.find_spec hExists).trans_le (hMono hj)
  rw [population_at_cut arrival t N hArrived hFuture, workload_at_cut arrival t N hArrived hFuture,
    ceil_ofReal, prefix_count arrival t ht N hArrived]

theorem conservation (arrival : ℕ → ℝ) (t : ℝ) :
    population arrival t + FiniteCountingWindows.natMeasure (departure arrival 0) (Iic t) =
      FiniteCountingWindows.natMeasure arrival (Iic t) := by
  apply PacketCountAccounting.conservation
  intro n
  rw [empty_eq]
  linarith [fifoDeparture_ge_arrival arrival n]
end ButterflyQueues.FifoPopulationAccounting
