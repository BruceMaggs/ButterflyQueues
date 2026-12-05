module
public import ButterflyQueues.LCFSEmptyRoot
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSEmptyWindow
open LCFSResidualStack LCFSPastReset

/-- An empty-window replay has no more work than the two-sided queue,
even when the window starts in the middle of a stationary busy period. -/
theorem run_workload_le (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (first : ℤ) (n : ℕ) :
    ((run [1] (gapsFrom arrival first) n).sum : ℝ) ≤
      TwoSidedFifo.waiting arrival (first + (n : ℤ)) + 1 := by
  induction n with
  | zero =>
    simpa only [run, List.sum_cons, List.sum_nil, add_zero, NNReal.coe_one,
      Nat.cast_zero] using (le_add_of_nonneg_left (TwoSidedFifo.waiting_nonneg arrival hStable first) :
        (1 : ℝ) ≤ TwoSidedFifo.waiting arrival first + 1)
  | succ n ih =>
    rw [sum_run_succ, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sub_def]
    have hGap : ((gapsFrom arrival first n : ℝ≥0) : ℝ) =
        arrival (first + (n : ℤ) + 1) - arrival (first + (n : ℤ)) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr (hMono (by omega)))
    rw [hGap, show first + ((n + 1 : ℕ) : ℤ) = first + (n : ℤ) + 1 by omega,
      TwoSidedFifo.waiting_recursion arrival hStable]
    have h := max_le_max_right (0 : ℝ) (sub_le_sub_right ih
      (arrival (first + (n : ℤ) + 1) - arrival (first + (n : ℤ))))
    rw [max_comm (TwoSidedFifo.waiting arrival (first + (n : ℤ)) + 1 - _) 0] at h
    linarith

/-- Any replay begun strictly before a genuine empty pre-arrival point
has exactly the stationary residual stack at that point. -/
theorem run_at_empty (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (first : ℤ) {n : ℕ} (hn : 0 < n)
    (hEmpty : TwoSidedFifo.waiting arrival (first + (n : ℤ)) = 0) :
    run [1] (gapsFrom arrival first) n = stack arrival (first + (n : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hClear : (run [1] (gapsFrom arrival first) m).sum ≤ gapsFrom arrival first m := by
    rw [← NNReal.coe_le_coe]
    have hWork := run_workload_le arrival hMono hStable first m
    have hRec := TwoSidedFifo.waiting_recursion arrival hStable (first + (m : ℤ))
    rw [show first + (m : ℤ) + 1 = first + ((m + 1 : ℕ) : ℤ) by omega, hEmpty] at hRec
    have hDrift := le_max_right (0 : ℝ)
      (TwoSidedFifo.waiting arrival (first + (m : ℤ)) + 1 -
        (arrival (first + ((m + 1 : ℕ) : ℤ)) - arrival (first + (m : ℤ))))
    rw [← hRec] at hDrift
    change _ ≤ (Real.toNNReal _ : ℝ)
    have hGap := Real.le_coe_toNNReal
      (arrival (first + (m : ℤ) + 1) - arrival (first + (m : ℤ)))
    rw [show first + (m : ℤ) + 1 = first + ((m + 1 : ℕ) : ℤ) by omega] at hGap
    rw [show first + (m : ℤ) + 1 = first + ((m + 1 : ℕ) : ℤ) by omega]
    linarith
  rw [run, arrive, serve_eq_nil_of_sum_le _ _ hClear]
  simp only [stack, distance_eq_zero_of_empty arrival _ hEmpty, Nat.cast_zero, sub_zero, run]

/-- Equality persists after the empty point under the actual LCFS recursion. -/
theorem run_after_empty (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (first : ℤ) {n : ℕ} (hn : 0 < n)
    (hEmpty : TwoSidedFifo.waiting arrival (first + (n : ℤ)) = 0) (m : ℕ) :
    run [1] (gapsFrom arrival first) (n + m) = stack arrival (first + ((n + m : ℕ) : ℤ)) := by
  induction m with
  | zero => simpa using run_at_empty arrival hMono hStable first hn hEmpty
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by omega, run, ih,
      show first + (((n + m) + 1 : ℕ) : ℤ) = (first + ((n + m : ℕ) : ℤ)) + 1 by omega,
      stack_recursion arrival hMono hStable]
    simp only [gapsFrom, Nat.cast_zero, add_zero]

/-- For any fixed arrival index, all sufficiently early empty-window
replays agree exactly with the physical two-sided stack. -/
theorem eventually_stack (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first < root →
      run [1] (gapsFrom arrival first) (i - first).toNat = stack arrival i := by
  obtain ⟨n, hn⟩ := exists_past_empty arrival hStable i
  refine ⟨i - (n : ℤ), by omega, ?_⟩
  intro first hFirst
  have hN : (((i - (n : ℤ) - first).toNat : ℕ) : ℤ) = i - (n : ℤ) - first :=
    Int.toNat_of_nonneg (by omega)
  have hPos : 0 < (i - (n : ℤ) - first).toNat := by omega
  have hEmpty : TwoSidedFifo.waiting arrival
      (first + (((i - (n : ℤ) - first).toNat : ℕ) : ℤ)) = 0 := by
    simpa only [hN, add_sub_cancel] using hn
  have h := run_after_empty arrival hMono hStable first hPos hEmpty n
  have hSum : (i - (n : ℤ) - first).toNat + n = (i - first).toNat := by omega
  rw [hSum, Int.toNat_of_nonneg (by omega : 0 ≤ i - first)] at h
  simpa only [add_sub_cancel] using h
/-- One finite past cutoff works for the entire future, rather than a
separate cutoff for each observation index. -/
theorem eventually_future_stacks (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first < root → ∀ j : ℤ, i ≤ j →
      run [1] (gapsFrom arrival first) (j - first).toNat = stack arrival j := by
  obtain ⟨n, hn⟩ := exists_past_empty arrival hStable i
  refine ⟨i - (n : ℤ), by omega, ?_⟩
  intro first hFirst j hj
  have hN : (((i - (n : ℤ) - first).toNat : ℕ) : ℤ) = i - (n : ℤ) - first :=
    Int.toNat_of_nonneg (by omega)
  have hM : (((j - (i - (n : ℤ))).toNat : ℕ) : ℤ) = j - (i - (n : ℤ)) :=
    Int.toNat_of_nonneg (by omega)
  have hPos : 0 < (i - (n : ℤ) - first).toNat := by omega
  have hEmpty : TwoSidedFifo.waiting arrival
      (first + (((i - (n : ℤ) - first).toNat : ℕ) : ℤ)) = 0 := by
    simpa only [hN, add_sub_cancel] using hn
  have h := run_after_empty arrival hMono hStable first hPos hEmpty
    (j - (i - (n : ℤ))).toNat
  have hSum : (i - (n : ℤ) - first).toNat + (j - (i - (n : ℤ))).toNat =
      (j - first).toNat := by omega
  rw [hSum, Int.toNat_of_nonneg (by omega : 0 ≤ j - first)] at h
  simpa only [add_sub_cancel] using h

/-- The same cutoff gives equality of the actual residual stacks at
every future real observation time, including arrivals and completions. -/
theorem eventually_current (gaps : BilateralRenewal.Gaps)
    (hStable : TwoSidedFifo.BackwardStable (BilateralRenewal.anchor gaps)) (i : ℤ) :
    ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first < root → ∀ t : ℝ,
      BilateralRenewal.anchor gaps i ≤ t → ∀ j : ℤ,
      LCFSStationaryStack.Bracket gaps t j →
      LCFSStationaryStack.current gaps t =
        serve (Real.toNNReal (t - BilateralRenewal.anchor gaps j))
          (run [1] (gapsFrom (BilateralRenewal.anchor gaps) first) (j - first).toNat) := by
  obtain ⟨root, hRoot, hFuture⟩ := eventually_future_stacks (BilateralRenewal.anchor gaps)
    (BilateralRenewal.anchor_monotone gaps) hStable i
  refine ⟨root, hRoot, ?_⟩
  intro first hFirst t ht j hBracket
  have hij : i ≤ j := by
    by_contra h
    have hOrder := BilateralRenewal.anchor_monotone gaps (show j + 1 ≤ i by omega)
    exact not_lt_of_ge (hOrder.trans ht) hBracket.2
  rw [LCFSStationaryStack.current_eq hBracket, hFuture first hFirst j hij]
end ButterflyQueues.LCFSEmptyWindow
