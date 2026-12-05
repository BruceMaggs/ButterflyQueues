module
public import ButterflyQueues.LCFSRealWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSFutureEmpty
open LCFSResidualStack LCFSPastReset LCFSSourcePaths

/-- A finite LCFS busy block begun at an empty pre-arrival state ends
at another empty pre-arrival state in the causal stationary queue. -/
theorem empty_after_busy (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (root : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival root = 0)
    (hClear : ∃ n, Clears arrival root n) :
    TwoSidedFifo.waiting arrival (root + (busyCount arrival root : ℤ)) = 0 := by
  let N := busyCount arrival root - 1
  have hPos := busyCount_positive arrival root
  have hN : N + 1 = busyCount arrival root := by dsimp only [N]; omega
  have hWork := run_workload arrival hMono hStable root hEmpty (N + 1)
  rw [sum_run_succ, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sub_def] at hWork
  have hBusy := run_busy_workload arrival hMono root hClear N (by dsimp only [N]; omega)
  rw [hBusy] at hWork
  have hGap : ((gapsFrom arrival root N : ℝ≥0) : ℝ) =
      arrival (root + (N : ℤ) + 1) - arrival (root + (N : ℤ)) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (hMono (by omega)))
  rw [hGap] at hWork
  have hClearance := (busyCount_spec arrival root hClear).1
  unfold departure at hClearance
  have hi : root + (N : ℤ) + 1 = root + (busyCount arrival root : ℤ) := by omega
  have hr : (N : ℝ) + 1 = (busyCount arrival root : ℝ) := by exact_mod_cast hN
  rw [hi] at hWork
  rw [max_eq_right (by linarith : (N : ℝ) + 1 + arrival root - arrival (root + (N : ℤ)) -
    (arrival (root + (busyCount arrival root : ℤ)) - arrival (root + (N : ℤ))) ≤ 0)] at hWork
  rw [hN] at hWork
  linarith

def resetIndex (arrival : ℤ → ℝ) (root : ℤ) : ℕ → ℤ
  | 0 => root
  | n + 1 => resetIndex arrival root n + (busyCount arrival (resetIndex arrival root n) : ℤ)

theorem resetIndex_lower (arrival : ℤ → ℝ) (root : ℤ) (n : ℕ) :
    root + (n : ℤ) ≤ resetIndex arrival root n := by
  induction n with
  | zero => simp [resetIndex]
  | succ n ih =>
    rw [resetIndex]
    have hp := busyCount_positive arrival (resetIndex arrival root n)
    omega

theorem resetIndex_empty (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (root : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival root = 0)
    (hClears : ∀ i : ℤ, ∃ n, Clears arrival i n) (n : ℕ) :
    TwoSidedFifo.waiting arrival (resetIndex arrival root n) = 0 := by
  induction n with
  | zero => exact hEmpty
  | succ n ih => exact empty_after_busy arrival hMono hStable _ ih (hClears _)

/-- Stable finite busy blocks give genuine empty pre-arrival points
arbitrarily far in the future, not just one empty point in the past. -/
theorem exists_future_empty (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival)
    (hClears : ∀ i : ℤ, ∃ n, Clears arrival i n) (j : ℤ) :
    ∃ i : ℤ, j ≤ i ∧ TwoSidedFifo.waiting arrival i = 0 := by
  let root : ℤ := 0 - (distance arrival 0 : ℤ)
  have hRoot : TwoSidedFifo.waiting arrival root = 0 := distance_spec arrival hStable 0
  by_cases hj : root ≤ j
  · let n := (j - root).toNat
    have hn : (n : ℤ) = j - root := Int.toNat_of_nonneg (sub_nonneg.mpr hj)
    refine ⟨resetIndex arrival root n, ?_, resetIndex_empty arrival hMono hStable root hRoot hClears n⟩
    have hl := resetIndex_lower arrival root n
    omega
  · exact ⟨root, (by omega), hRoot⟩

theorem exists_empty_after_time (gaps : BilateralRenewal.Gaps)
    (hFuture : Filter.Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (BilateralRenewal.anchor gaps))
    (hClears : ∀ i : ℤ, ∃ n, Clears (BilateralRenewal.anchor gaps) i n) (T : ℝ) :
    ∃ i : ℤ, T ≤ BilateralRenewal.anchor gaps i ∧
      TwoSidedFifo.waiting (BilateralRenewal.anchor gaps) i = 0 := by
  obtain ⟨j, hj⟩ := (hFuture.eventually (Filter.eventually_ge_atTop T)).exists
  obtain ⟨i, hi, he⟩ := exists_future_empty (BilateralRenewal.anchor gaps)
    (BilateralRenewal.anchor_monotone gaps) hStable hClears (j : ℤ)
  exact ⟨i, hj.trans (BilateralRenewal.anchor_monotone gaps hi), he⟩
end ButterflyQueues.LCFSFutureEmpty