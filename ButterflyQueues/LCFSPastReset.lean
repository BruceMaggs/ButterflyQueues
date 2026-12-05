module
public import ButterflyQueues.LCFSResidualStack
public import ButterflyQueues.FinitePastCoupling
public import ButterflyQueues.TwoSidedFifo
public import ButterflyQueues.BilateralSelection

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology BigOperators NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSPastReset
open LCFSResidualStack

theorem truncated_attained (z : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    ∃ k ≤ n, FinitePastCoupling.truncated z i n = Loynes.pastSum z i k := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk, hEq⟩ := ih
    by_cases h : Loynes.pastSum z i (n + 1) ≤ FinitePastCoupling.truncated z i n
    · exact ⟨k, Nat.le_succ_of_le hk, by rw [FinitePastCoupling.truncated, max_eq_left h, hEq]⟩
    · exact ⟨n + 1, le_rfl, max_eq_right (le_of_lt (lt_of_not_ge h))⟩

/-- Negative backward drift gives a genuine empty point in the finite past,
not merely convergence of finite-past workloads to a supremum. -/
theorem exists_past_empty (arrival : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    ∃ n : ℕ, TwoSidedFifo.waiting arrival (i - (n : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (FinitePastCoupling.eventually_truncated_eq
    (TwoSidedFifo.increment arrival) i (hStable i)).exists
  obtain ⟨n, _, hn⟩ := truncated_attained (TwoSidedFifo.increment arrival) i N
  have hAttain : Loynes.pastSum (TwoSidedFifo.increment arrival) i n =
      TwoSidedFifo.waiting arrival i := hn.symm.trans hN
  refine ⟨n, le_antisymm ?_ (TwoSidedFifo.waiting_nonneg arrival hStable _)⟩
  apply ciSup_le
  intro m
  have hBound := le_ciSup (Loynes.pastSum_bounded _ i (hStable i)) (n + m)
  change Loynes.pastSum (TwoSidedFifo.increment arrival) i (n + m) ≤ TwoSidedFifo.waiting arrival i at hBound
  rw [← hAttain, TwoSidedFifo.pastSum_eq, TwoSidedFifo.pastSum_eq] at hBound
  rw [TwoSidedFifo.pastSum_eq]
  have hIndex : i - ((n + m : ℕ) : ℤ) = i - (n : ℤ) - (m : ℤ) := by omega
  rw [hIndex] at hBound
  push_cast at hBound
  linarith

def distance (arrival : ℤ → ℝ) (i : ℤ) : ℕ :=
  Nat.nth (fun n : ℕ => TwoSidedFifo.waiting arrival (i - (n : ℤ)) = 0) 0

theorem distance_spec (arrival : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    TwoSidedFifo.waiting arrival (i - (distance arrival i : ℤ)) = 0 := by
  have h := exists_past_empty arrival hStable i
  rw [distance, Nat.nth_zero_of_exists h]
  exact Nat.find_spec h

theorem measurable_distance (i : ℤ) : Measurable (fun arrival : ℤ → ℝ => distance arrival i) := by
  apply BilateralSelection.measurable_nth
  intro n
  exact measurableSet_eq_fun (TwoSidedFifo.measurable_waiting id (fun j => measurable_pi_apply j) _) measurable_const

def gapsFrom (arrival : ℤ → ℝ) (first : ℤ) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (arrival (first + (k : ℤ) + 1) - arrival (first + (k : ℤ)))

theorem measurable_gapsFrom (first : ℤ) : Measurable (fun arrival : ℤ → ℝ => gapsFrom arrival first) :=
  measurable_pi_iff.mpr (fun _k => measurable_real_toNNReal.comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))

/-- Post-arrival stack, replayed from the most recent empty pre-arrival
workload. It is defined on the original two-sided arrival sample itself. -/
def stack (arrival : ℤ → ℝ) (i : ℤ) : State :=
  run [1] (gapsFrom arrival (i - (distance arrival i : ℤ))) (distance arrival i)

theorem measurable_stack (i : ℤ) : Measurable (fun arrival : ℤ → ℝ => stack arrival i) := by
  have hFixed (n : ℕ) : Measurable (fun arrival : ℤ → ℝ =>
      run [1] (gapsFrom arrival (i - (n : ℤ))) n) :=
    (measurable_run n).comp (measurable_const.prodMk (measurable_gapsFrom _))
  exact FiniteListSpace.measurable_eval _ hFixed _ (measurable_distance i)

theorem waiting_past_congr {arrival other : ℤ → ℝ} (i : ℤ)
    (h : ∀ j ≤ i, arrival j = other j) :
    TwoSidedFifo.waiting arrival i = TwoSidedFifo.waiting other i := by
  unfold TwoSidedFifo.waiting Loynes.backwardWorkload
  congr 1
  funext n
  rw [TwoSidedFifo.pastSum_eq, TwoSidedFifo.pastSum_eq, h i le_rfl,
    h (i - (n : ℤ)) (by omega)]

theorem distance_past_congr {arrival other : ℤ → ℝ} (i : ℤ)
    (h : ∀ j ≤ i, arrival j = other j) : distance arrival i = distance other i := by
  unfold distance
  congr 1
  funext n
  rw [waiting_past_congr (i - (n : ℤ)) (fun j hj => h j (by omega))]

/-- Exact causality for the infinite-past construction: changing every
future arrival leaves the current stack unchanged. No law is assumed. -/
theorem stack_past_congr {arrival other : ℤ → ℝ} (i : ℤ)
    (h : ∀ j ≤ i, arrival j = other j) : stack arrival i = stack other i := by
  have hDistance := distance_past_congr i h
  unfold stack
  rw [hDistance]
  apply run_prefix
  intro k hk
  unfold gapsFrom
  rw [h _ (by omega), h _ (by omega)]

theorem stack_unit_bound (arrival : ℤ → ℝ) (i : ℤ) :
    ∀ r ∈ stack arrival i, r ≤ 1 :=
  run_unit_bound (by simp) _ _

theorem run_workload (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (first : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival first = 0) (n : ℕ) :
    ((run [1] (gapsFrom arrival first) n).sum : ℝ) =
      TwoSidedFifo.waiting arrival (first + (n : ℤ)) + 1 := by
  induction n with
  | zero => simp [run, hEmpty]
  | succ n ih =>
    rw [sum_run_succ, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sub_def, ih]
    have hGap : ((gapsFrom arrival first n : ℝ≥0) : ℝ) =
        arrival (first + (n : ℤ) + 1) - arrival (first + (n : ℤ)) := by
      exact Real.coe_toNNReal _ (sub_nonneg.mpr (hMono (by omega)))
    rw [hGap]
    have hIndex : first + ((n + 1 : ℕ) : ℤ) = (first + (n : ℤ)) + 1 := by omega
    rw [hIndex, TwoSidedFifo.waiting_recursion arrival hStable]
    rw [max_comm]
    ring

theorem stack_workload (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    ((stack arrival i).sum : ℝ) = TwoSidedFifo.waiting arrival i + 1 := by
  have h := run_workload arrival hMono hStable (i - (distance arrival i : ℤ))
    (distance_spec arrival hStable i) (distance arrival i)
  simpa only [stack, sub_add_cancel] using h

theorem serve_eq_nil_of_sum_le (elapsed : ℝ≥0) (residuals : State)
    (h : residuals.sum ≤ elapsed) : serve elapsed residuals = [] := by
  induction residuals generalizing elapsed with
  | nil => rfl
  | cons r rest ih =>
    have hR : r ≤ elapsed := (le_add_of_nonneg_right (show 0 ≤ rest.sum from bot_le)).trans h
    simp only [serve, hR, ↓reduceIte]
    apply ih
    apply (le_tsub_iff_left hR).mpr
    simpa only [List.sum_cons, add_comm] using h

theorem serve_stack_at_empty (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival (i + 1) = 0) :
    serve (gapsFrom arrival i 0) (stack arrival i) = [] := by
  apply serve_eq_nil_of_sum_le
  rw [← NNReal.coe_le_coe, stack_workload arrival hMono hStable]
  simp only [gapsFrom, Nat.cast_zero, add_zero]
  have h := TwoSidedFifo.waiting_recursion arrival hStable i
  rw [hEmpty] at h
  have hLe := le_max_right (0 : ℝ) (TwoSidedFifo.waiting arrival i + 1 - (arrival (i + 1) - arrival i))
  rw [← h] at hLe
  exact (by linarith : TwoSidedFifo.waiting arrival i + 1 ≤ arrival (i + 1) - arrival i) |>.trans
    (Real.le_coe_toNNReal _)

theorem distance_eq_zero_of_empty (arrival : ℤ → ℝ) (i : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival i = 0) : distance arrival i = 0 := by
  have hExists : ∃ n : ℕ, TwoSidedFifo.waiting arrival (i - (n : ℤ)) = 0 := ⟨0, by simpa using hEmpty⟩
  rw [distance, Nat.nth_zero_of_exists hExists]
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' hExists (by simpa using hEmpty)

theorem distance_succ_of_nonempty (arrival : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ)
    (hNonempty : TwoSidedFifo.waiting arrival (i + 1) ≠ 0) :
    distance arrival (i + 1) = distance arrival i + 1 := by
  have hOld := exists_past_empty arrival hStable i
  have hNew := exists_past_empty arrival hStable (i + 1)
  have hOldFind : distance arrival i = Nat.find hOld := Nat.nth_zero_of_exists hOld
  have hNewFind : distance arrival (i + 1) = Nat.find hNew := Nat.nth_zero_of_exists hNew
  apply le_antisymm
  · rw [hNewFind]
    apply Nat.find_min'
    have h := distance_spec arrival hStable i
    convert h using 1
    congr 1
    omega
  · have hNotZero : distance arrival (i + 1) ≠ 0 := by
      intro hZero
      have h := distance_spec arrival hStable (i + 1)
      simp only [hZero, Nat.cast_zero, sub_zero] at h
      exact hNonempty h
    have hLe : distance arrival i ≤ distance arrival (i + 1) - 1 := by
      rw [hOldFind]
      apply Nat.find_min'
      have h := distance_spec arrival hStable (i + 1)
      convert h using 1
      congr 1
      omega
    omega

/-- The causal two-sided construction obeys the actual LCFS stack
recursion at every arrival, rather than only the workload recursion. -/
theorem stack_recursion (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    stack arrival (i + 1) = arrive (gapsFrom arrival i 0) (stack arrival i) := by
  by_cases hEmpty : TwoSidedFifo.waiting arrival (i + 1) = 0
  · rw [show stack arrival (i + 1) = [1] by
      simp only [stack, distance_eq_zero_of_empty arrival (i + 1) hEmpty, run]]
    rw [arrive, serve_stack_at_empty arrival hMono hStable i hEmpty]
  · rw [stack, distance_succ_of_nonempty arrival hStable i hEmpty, run]
    have hFirst : i + 1 - ((distance arrival i + 1 : ℕ) : ℤ) = i - (distance arrival i : ℤ) := by omega
    rw [hFirst]
    change arrive _ (stack arrival i) = _
    congr 1
    simp only [gapsFrom, sub_add_cancel, Nat.cast_zero, add_zero]

theorem stack_translate (arrival : ℤ → ℝ) (shift : ℝ) (i : ℤ) :
    stack (fun j => arrival j + shift) i = stack arrival i := by
  have hDistance : distance (fun j => arrival j + shift) i = distance arrival i := by
    unfold distance
    simp_rw [TwoSidedFifo.waiting_translate]
  have hGaps (first : ℤ) : gapsFrom (fun j => arrival j + shift) first = gapsFrom arrival first := by
    funext k
    unfold gapsFrom
    congr 1
    ring
  simp only [stack, hDistance, hGaps]

theorem stack_relabel (arrival : ℤ → ℝ) (shift i : ℤ) :
    stack (fun j => arrival (j + shift)) i = stack arrival (i + shift) := by
  have hDistance : distance (fun j => arrival (j + shift)) i = distance arrival (i + shift) := by
    unfold distance
    congr 1
    funext n
    rw [TwoSidedFifo.waiting_relabel]
    congr 2
    omega
  simp only [stack, hDistance]
  congr 1
  funext k
  unfold gapsFrom
  have hOne : i - (distance arrival (i + shift) : ℤ) + (k : ℤ) + 1 + shift =
      i + shift - (distance arrival (i + shift) : ℤ) + (k : ℤ) + 1 := by omega
  have hTwo : i - (distance arrival (i + shift) : ℤ) + (k : ℤ) + shift =
      i + shift - (distance arrival (i + shift) : ℤ) + (k : ℤ) := by omega
  dsimp only
  rw [hOne, hTwo]

theorem serve_positive {residuals : State} (h : ∀ r ∈ residuals, 0 < r) (elapsed : ℝ≥0) :
    ∀ r ∈ serve elapsed residuals, 0 < r := by
  induction residuals generalizing elapsed with
  | nil => simp [serve]
  | cons r rest ih =>
    simp only [serve]
    split_ifs with hLe
    · exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) _
    · intro s hs
      rcases List.mem_cons.mp hs with hs | hs
      · subst s
        exact tsub_pos_iff_not_le.mpr hLe
      · exact h s (List.mem_cons_of_mem _ hs)

theorem run_positive (gaps : ℕ → ℝ≥0) (n : ℕ) : ∀ r ∈ run [1] gaps n, 0 < r := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · subst r; exact zero_lt_one
    · exact serve_positive ih _ r hr

theorem stack_positive (arrival : ℤ → ℝ) (i : ℤ) : ∀ r ∈ stack arrival i, 0 < r :=
  run_positive _ _

theorem serve_zero_of_positive {residuals : State} (h : ∀ r ∈ residuals, 0 < r) :
    serve 0 residuals = residuals := by
  cases residuals with
  | nil => rfl
  | cons r rest =>
    have hr := h r (List.mem_cons_self ..)
    simp only [serve, not_le.mpr hr, ↓reduceIte, tsub_zero]

end ButterflyQueues.LCFSPastReset
