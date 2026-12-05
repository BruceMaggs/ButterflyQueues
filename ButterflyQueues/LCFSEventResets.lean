module
public import ButterflyQueues.LCFSDrainTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSEventResets
open LCFSResidualStack LCFSEventIteration LCFSChronologicalTrace LCFSContinuingExplorer
  LCFSContinuingClock BilateralRenewal

theorem count_step_le (tracked : Tracked) : (trackedNext tracked).2 ≤ tracked.2 + 1 := by
  classical
  unfold trackedNext
  split_ifs <;> dsimp only <;> omega

/-- Every positive arrival count is reached by the actual chronological
explorer, which advances that count exactly once at each arrival. -/
theorem exists_count (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (j : ℕ) (hj : 1 ≤ j) :
    ∃ n : ℕ, ((trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)).2 = j := by
  let count (n : ℕ) := ((trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)).2
  have hExists : ∃ n : ℕ, j ≤ count n := by
    refine ⟨2 * j, ?_⟩
    have hb := source_balance gaps hGaps (2 * j)
    change 2 * j + _ + 1 = 2 * count (2 * j) at hb
    omega
  have hAt : j ≤ count (Nat.find hExists) := Nat.find_spec hExists
  refine ⟨Nat.find hExists, ?_⟩
  change count (Nat.find hExists) = j
  cases hn : Nat.find hExists with
  | zero =>
    rw [hn] at hAt
    change j ≤ 1 at hAt
    change 1 = j
    omega
  | succ n =>
    have hPrev : ¬j ≤ count n := Nat.find_min hExists (by omega)
    have hStep : count (n + 1) ≤ count n + 1 := by
      dsimp only [count]
      rw [Function.iterate_succ_apply']
      exact count_step_le _
    rw [hn] at hAt
    omega

/-- A genuine empty source input is accompanied by an actual empty
event history between the preceding input epoch and this input epoch. -/
theorem empty_event_at_input (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (j : ℕ) (hj : 1 ≤ j) (hJ : TwoSidedFifo.waiting (anchor gaps) (j : ℤ) = 0) :
    ∃ n : ℕ, ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.1 = [] ∧
      anchor gaps ((j : ℤ) - 1) ≤ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ∧
      ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ anchor gaps (j : ℤ) := by
  obtain ⟨n, hn⟩ := exists_count gaps hGaps j hj
  let tracked := (trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)
  have hc : SourceClock gaps tracked := source_clock_iterate gaps n
  have hf : tracked.1 = (next^[n]) (LCFSTermination.sourceSample gaps) := tracked_iterate_fst _ _ _
  have hjCount : tracked.2 = j := hn
  have hReg : RegularRaw tracked.1 := by
    rw [hf]; exact regular_iterate (source_regular gaps hGaps) n
  have hw := LCFSDrainTrace.work_fits_before_empty_input gaps hStable tracked hc
    (LCFSSourceReplay.source_agrees gaps hGaps hStable hEmpty n) hReg.gap_nonneg (by rw [hjCount]; exact hJ)
  obtain ⟨m, hmLen, hmEmpty, hmClock⟩ := LCFSDrainTrace.drains tracked.1.1.1.1.length tracked.1 le_rfl hw
  have heq : (next^[m]) tracked.1 = (next^[n + m]) (LCFSTermination.sourceSample gaps) := by
    rw [hf, ← Function.iterate_add_apply, Nat.add_comm]
  refine ⟨n + m, heq ▸ hmEmpty, ?_, ?_⟩
  · have hMono := LCFSRealWindows.clock_monotone tracked.1 hReg (Nat.zero_le m)
    change tracked.1.1.1.2.1 ≤ ((next^[m]) tracked.1).1.1.2.1 at hMono
    have hLast := hc.last_epoch
    rw [hjCount] at hLast
    exact hLast.trans (heq ▸ hMono)
  · have hNext := hc.next_epoch
    rw [hjCount] at hNext
    exact heq ▸ (hmClock.trans_eq hNext)

/-- The source-driven chronological queue has a genuine empty event
history after every prescribed real time, including at tied boundaries. -/
theorem exists_future_empty_event (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (T : ℝ) :
    ∃ n : ℕ, ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.1 = [] ∧
      T < ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  obtain ⟨J, hJ⟩ := (hFuture.eventually (Filter.eventually_ge_atTop (T + 1))).exists
  obtain ⟨i, hi, hI⟩ := LCFSFutureEmpty.exists_future_empty (anchor gaps)
    (anchor_monotone gaps) hStable hClears ((J : ℤ) + 1)
  let j := i.toNat
  have hjCast : (j : ℤ) = i := Int.toNat_of_nonneg (by omega)
  have hj : 1 ≤ j := by omega
  obtain ⟨n, hnEmpty, hnLow, hnHigh⟩ := empty_event_at_input gaps hGaps hStable hEmpty j hj
    (by rw [hjCast]; exact hI)
  refine ⟨n, hnEmpty, ?_⟩
  have hAnchor : anchor gaps (J : ℤ) ≤ anchor gaps ((j : ℤ) - 1) := anchor_monotone gaps (by omega)
  linarith
end ButterflyQueues.LCFSEventResets