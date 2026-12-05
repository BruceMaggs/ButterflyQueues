module
public import ButterflyQueues.LCFSFutureEmpty
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSDrainTrace
open LCFSResidualStack LCFSEventIteration LCFSContinuingExplorer LCFSContinuingClock

/-- If all present work fits before the next input, the actual event
explorer reaches an empty history after finitely many completions. -/
theorem drains (N : ℕ) (sample : LCFSTermination.Raw)
    (hLength : sample.1.1.1.length ≤ N)
    (hWork : (sample.1.1.1.sum : ℝ) ≤ sample.2) :
    ∃ n : ℕ, n ≤ N ∧ ((next^[n]) sample).1.1.1 = [] ∧
      ((next^[n]) sample).1.1.2.1 ≤ sample.1.1.2.1 + sample.2 := by
  induction N generalizing sample with
  | zero =>
    have he : sample.1.1.1 = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨0, le_rfl, he, ?_⟩
    have hg : 0 ≤ sample.2 := by simpa only [he, List.sum_nil, NNReal.coe_zero] using hWork
    exact le_add_of_nonneg_right hg
  | succ N ih =>
    cases hs : sample.1.1.1 with
    | nil =>
      refine ⟨0, Nat.zero_le _, hs, ?_⟩
      have hg : 0 ≤ sample.2 := by simpa only [hs, List.sum_nil, NNReal.coe_zero] using hWork
      exact le_add_of_nonneg_right hg
    | cons r rest =>
      have ht : Queue.threshold sample.1.1 = (r : ℝ) := by
        unfold Queue.threshold LCFSClockRestart.serviceThreshold
        rw [hs]
        rfl
      have hw : (r : ℝ) + (rest.sum : ℝ) ≤ sample.2 := by
        simpa only [hs, List.sum_cons, NNReal.coe_add] using hWork
      have ha : ¬arrives sample := by
        intro ha
        rcases ha with he | he
        · have he' := List.length_eq_zero_iff.mp he
          rw [hs] at he'
          cases he'
        · rw [ht] at he
          have hp := NNReal.coe_nonneg rest.sum
          linarith
      have hn : (next sample).1.1.1 = rest := by
        rw [next_completion ha]
        change sample.1.1.1.drop 1 = rest
        rw [hs]; rfl
      have hLenNext : (next sample).1.1.1.length ≤ N := by
        rw [hn]
        rw [hs, List.length_cons] at hLength
        omega
      have hWorkNext : ((next sample).1.1.1.sum : ℝ) ≤ (next sample).2 := by
        rw [next_completion ha]
        change ((sample.1.1.1.drop 1).sum : ℝ) ≤ sample.2 - Queue.threshold sample.1.1
        rw [hs, ht]
        change (rest.sum : ℝ) ≤ sample.2 - r
        linarith
      obtain ⟨n, hnN, hEmpty, hClock⟩ := ih (next sample) hLenNext hWorkNext
      refine ⟨n + 1, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact hEmpty
      · rw [Function.iterate_succ_apply]
        have hc : (next sample).1.1.2.1 + (next sample).2 = sample.1.1.2.1 + sample.2 := by
          rw [next_completion ha]
          change sample.1.1.2.1 + Queue.threshold sample.1.1 + (sample.2 - Queue.threshold sample.1.1) = _
          ring
        exact hClock.trans_eq hc

/-- An empty pre-arrival point in the causal source provides enough
remaining time to drain the explorer's entire present residual stack. -/
theorem work_fits_before_empty_input (gaps : BilateralRenewal.Gaps)
    (hStable : TwoSidedFifo.BackwardStable (BilateralRenewal.anchor gaps))
    (tracked : Tracked) (hClock : SourceClock gaps tracked)
    (hAgree : LCFSSourceReplay.Agrees gaps tracked)
    (hGap : 0 ≤ tracked.1.2)
    (hEmpty : TwoSidedFifo.waiting (BilateralRenewal.anchor gaps) (tracked.2 : ℤ) = 0) :
    (tracked.1.1.1.1.sum : ℝ) ≤ tracked.1.2 := by
  have hi : (tracked.2 : ℤ) - 1 + 1 = (tracked.2 : ℤ) := by omega
  have hr := TwoSidedFifo.waiting_recursion (BilateralRenewal.anchor gaps) hStable ((tracked.2 : ℤ) - 1)
  rw [hi, hEmpty] at hr
  have hb := le_max_right (0 : ℝ)
    (TwoSidedFifo.waiting (BilateralRenewal.anchor gaps) ((tracked.2 : ℤ) - 1) + 1 -
      (BilateralRenewal.anchor gaps (tracked.2 : ℤ) - BilateralRenewal.anchor gaps ((tracked.2 : ℤ) - 1)))
  rw [← hr] at hb
  change tracked.1.1.1.1 = _ at hAgree
  rw [hAgree, sum_serve, NNReal.coe_sub_def,
    LCFSPastReset.stack_workload _ (BilateralRenewal.anchor_monotone gaps) hStable,
    Real.coe_toNNReal _ (sub_nonneg.mpr hClock.last_epoch)]
  apply max_le
  · linarith [hClock.next_epoch]
  · exact hGap
end ButterflyQueues.LCFSDrainTrace