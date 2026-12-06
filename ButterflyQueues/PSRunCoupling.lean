module
public import ButterflyQueues.PSStationaryState
public import ButterflyQueues.PSReplayCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSRunCoupling
open PSServiceDynamics PSArrivalDynamics PSPastReset

theorem run_sum_mono {s t : State} (hs : PSNormalization.Good s) (ht : PSNormalization.Good t)
    (hw : s.sum ≤ t.sum) (gaps : ℕ → NNReal) (n : ℕ) :
    (run s gaps n).sum ≤ (run t gaps n).sum := by
  induction n with
  | zero => exact hw
  | succ n ih =>
      rw [workload_succ s hs.1 hs.2, workload_succ t ht.1 ht.2]
      exact add_le_add (tsub_le_tsub_right ih _) le_rfl

theorem run_stack (arrival : ℤ → ℝ) (hm : Monotone arrival)
    (hs : TwoSidedFifo.BackwardStable arrival) (first : ℤ) (n : ℕ) :
    run (stack arrival first) (gapsFrom arrival first) n = stack arrival (first + n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
      rw [run, ih]
      have he : first + ((n + 1 : ℕ) : ℤ) = (first + (n : ℤ)) + 1 := by omega
      rw [he, stack_recursion arrival hm hs]
      congr 1
      simp only [gapsFrom, Nat.cast_zero, add_zero]

theorem unit_sum_bound (arrival : ℤ → ℝ) (hm : Monotone arrival)
    (hs : TwoSidedFifo.BackwardStable arrival) (first : ℤ) (n : ℕ) :
    (run [1] (gapsFrom arrival first) n).sum ≤ (stack arrival (first + n)).sum := by
  rw [← run_stack arrival hm hs first n]
  apply run_sum_mono (by simp [PSNormalization.Good, PSRegularTrace.UnitBound])
    ⟨stack_ordered arrival first, stack_unit_bound arrival first⟩
  rw [← NNReal.coe_le_coe, stack_workload arrival hm hs]
  simp only [List.sum_singleton, NNReal.coe_one]
  have h := TwoSidedFifo.waiting_nonneg arrival hs first
  linarith

theorem run_from_before_empty (arrival : ℤ → ℝ) (hm : Monotone arrival)
    (hs : TwoSidedFifo.BackwardStable arrival) (first : ℤ) (n : ℕ)
    (hReset : ∃ m ≤ n, TwoSidedFifo.waiting arrival (first + m) = 0) :
    run [1] (gapsFrom arrival first) n = stack arrival (first + n) := by
  induction n with
  | zero =>
      obtain ⟨m, hm, he⟩ := hReset
      have hz : m = 0 := by omega
      subst m
      simp only [Nat.cast_zero, add_zero] at he ⊢
      simp [run, stack, distance_eq_zero_of_empty arrival first he]
  | succ n ih =>
      have he : first + ((n + 1 : ℕ) : ℤ) = (first + (n : ℤ)) + 1 := by omega
      by_cases hEmpty : TwoSidedFifo.waiting arrival (first + ((n + 1 : ℕ) : ℤ)) = 0
      · have hServe := serve_stack_at_empty arrival hm hs (first + n) (by simpa only [← he] using hEmpty)
        have hGap : gapsFrom arrival (first + n) 0 = gapsFrom arrival first n := by
          simp only [gapsFrom, Nat.cast_zero, add_zero]
        rw [hGap] at hServe
        have hWork : (stack arrival (first + n)).sum ≤ gapsFrom arrival first n := by
          have hSum := congrArg List.sum hServe
          rw [sum_serve _ _ (stack_ordered arrival _), List.sum_nil] at hSum
          exact tsub_eq_zero_iff_le.mp hSum
        have hRunServe : serve (gapsFrom arrival first n) (run [1] (gapsFrom arrival first) n) = [] := by
          apply serve_eq_nil_of_sum_le _ _ (run_ordered (by simp) (by simp [PSRegularTrace.UnitBound]) _ _)
          exact (unit_sum_bound arrival hm hs first n).trans hWork
        rw [run, arrive, hRunServe]
        simp only [List.nil_append]
        rw [stack, distance_eq_zero_of_empty arrival _ hEmpty]
        rfl
      · obtain ⟨m, hmN, hmEmpty⟩ := hReset
        have hmLe : m ≤ n := by
          by_contra hn
          have hmEq : m = n + 1 := by omega
          subst m
          exact hEmpty hmEmpty
        rw [run, ih ⟨m, hmLe, hmEmpty⟩, he, stack_recursion arrival hm hs]
        congr 1
        simp only [gapsFrom, Nat.cast_zero, add_zero]
theorem from_earlier_index (arrival : ℤ → ℝ) (hm : Monotone arrival)
    (hs : TwoSidedFifo.BackwardStable arrival) (i : ℤ) (n : ℕ) (hn : distance arrival i ≤ n) :
    run [1] (gapsFrom arrival (i - (n : ℤ))) n = stack arrival i := by
  have hReset : ∃ m ≤ n, TwoSidedFifo.waiting arrival (i - (n : ℤ) + m) = 0 := by
    refine ⟨n - distance arrival i, Nat.sub_le _ _, ?_⟩
    have he : i - (n : ℤ) + ((n - distance arrival i : ℕ) : ℤ) = i - (distance arrival i : ℤ) := by omega
    rw [he]
    exact distance_spec arrival hs i
  simpa only [sub_add_cancel] using run_from_before_empty arrival hm hs (i - (n : ℤ)) n hReset

theorem eventually_from_past (arrival : ℤ → ℝ) (hm : Monotone arrival)
    (hs : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, run [1] (gapsFrom arrival (i - (n : ℤ))) n = stack arrival i := by
  filter_upwards [eventually_ge_atTop (distance arrival i)] with n hn
  exact from_earlier_index arrival hm hs i n hn

theorem current_from_earlier {gaps : BilateralRenewal.Gaps} {t : ℝ} {i : ℤ}
    (hs : TwoSidedFifo.BackwardStable (BilateralRenewal.anchor gaps))
    (hb : PSStationaryState.Bracket gaps t i) (n : ℕ)
    (hn : distance (BilateralRenewal.anchor gaps) i ≤ n) :
    serve (Real.toNNReal (t - BilateralRenewal.anchor gaps i))
      (run [1] (gapsFrom (BilateralRenewal.anchor gaps) (i - (n : ℤ))) n) =
        PSStationaryState.current gaps t := by
  rw [from_earlier_index _ (BilateralRenewal.anchor_monotone gaps) hs i n hn,
    PSStationaryState.current_eq hb]
end ButterflyQueues.PSRunCoupling