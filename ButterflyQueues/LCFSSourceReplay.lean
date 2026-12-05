module
public import ButterflyQueues.LCFSObservationDepartures
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSSourceReplay
open LCFSResidualStack LCFSPastReset LCFSEventIteration LCFSChronologicalTrace
  LCFSContinuingExplorer LCFSContinuingClock BilateralRenewal

def Agrees (gaps : Gaps) (tracked : Tracked) : Prop :=
  tracked.1.1.1.1 = serve (Real.toNNReal (tracked.1.1.1.2.1 - anchor gaps ((tracked.2 : ℤ) - 1)))
    (stack (anchor gaps) ((tracked.2 : ℤ) - 1))

theorem serve_threshold (sample : LCFSTermination.Raw)
    (hPos : ∀ r ∈ sample.1.1.1, 0 < r) :
    serve (Real.toNNReal (Queue.threshold sample.1.1)) sample.1.1.1 = sample.1.1.1.drop 1 := by
  cases hStack : sample.1.1.1 with
  | nil => rfl
  | cons r rest =>
    have ht : Queue.threshold sample.1.1 = (r : ℝ) := by
      unfold Queue.threshold LCFSClockRestart.serviceThreshold
      rw [hStack]
      rfl
    rw [ht]
    change serve (Real.toNNReal (r : ℝ)) (r :: rest) = rest
    rw [Real.toNNReal_coe, serve, ite_eq_left le_rfl, tsub_self]
    exact serve_zero_of_positive (fun s hs => hPos s (by rw [hStack]; exact List.mem_cons_of_mem r hs))

theorem Agrees.advance {gaps : Gaps}
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    {tracked : Tracked} (hClock : SourceClock gaps tracked)
    (hReg : RegularRaw tracked.1)
    (hPos : ∀ r ∈ tracked.1.1.1.1, 0 < r) (h : Agrees gaps tracked) :
    Agrees gaps (trackedNext tracked) := by
  classical
  rcases tracked with ⟨sample, count⟩
  change sample.1.1.1 = serve (Real.toNNReal (sample.1.1.2.1 - anchor gaps ((count : ℤ) - 1)))
    (stack (anchor gaps) ((count : ℤ) - 1)) at h
  have hAge : 0 ≤ sample.1.1.2.1 - anchor gaps ((count : ℤ) - 1) := sub_nonneg.mpr hClock.last_epoch
  by_cases ha : arrives sample
  · rw [trackedNext, ite_eq_left ha, next_arrival ha]
    change (1 :: serve (Real.toNNReal sample.2) sample.1.1.1) =
      serve (Real.toNNReal (sample.1.1.2.1 + sample.2 - anchor gaps (((count + 1 : ℕ) : ℤ) - 1)))
        (stack (anchor gaps) (((count + 1 : ℕ) : ℤ) - 1))
    have hIdx : (((count + 1 : ℕ) : ℤ) - 1) = (count : ℤ) := by omega
    rw [hIdx, hClock.next_epoch, sub_self, Real.toNNReal_zero]
    have hRec := stack_recursion (anchor gaps) (anchor_monotone gaps) hStable ((count : ℤ) - 1)
    rw [show (count : ℤ) - 1 + 1 = (count : ℤ) by omega] at hRec
    rw [hRec]
    have hNorm : serve 0 (arrive (gapsFrom (anchor gaps) ((count : ℤ) - 1) 0)
        (stack (anchor gaps) ((count : ℤ) - 1))) =
        arrive (gapsFrom (anchor gaps) ((count : ℤ) - 1) 0)
        (stack (anchor gaps) ((count : ℤ) - 1)) := by
      rw [arrive, serve, ite_eq_right (by norm_num : ¬(1 : ℝ≥0) ≤ 0), tsub_zero]
    rw [hNorm, arrive, h, serve_add, ← Real.toNNReal_add hAge hReg.gap_nonneg]
    congr 2
    unfold gapsFrom
    congr 1
    simp only [Nat.cast_zero, add_zero]
    rw [show (count : ℤ) - 1 + 1 = (count : ℤ) by omega]
    linarith [hClock.next_epoch]
  · rw [trackedNext, ite_eq_right ha, next_completion ha]
    change sample.1.1.1.drop 1 =
      serve (Real.toNNReal (sample.1.1.2.1 + Queue.threshold sample.1.1 - anchor gaps ((count : ℤ) - 1)))
        (stack (anchor gaps) ((count : ℤ) - 1))
    have ht : 0 ≤ Queue.threshold sample.1.1 := LCFSClockRestart.serviceThreshold_nonneg _
    rw [← serve_threshold sample hPos, h, serve_add, ← Real.toNNReal_add hAge ht]
    congr 2
    ring

theorem source_agrees (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0) (n : ℕ) :
    Agrees gaps ((trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)) := by
  induction n with
  | zero =>
    have hs := LCFSEmptyRoot.stack_from_empty (anchor gaps) (anchor_monotone gaps) hStable 0 hEmpty 0
    simp only [Nat.cast_zero, add_zero, run] at hs
    change [1] = serve (Real.toNNReal (0 - anchor gaps ((1 : ℤ) - 1))) (stack (anchor gaps) ((1 : ℤ) - 1))
    norm_num only [sub_self, anchor_zero, Real.toNNReal_zero]
    rw [hs, serve, ite_eq_right (by norm_num : ¬(1 : ℝ≥0) ≤ 0), tsub_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply ih.advance hStable (source_clock_iterate gaps n)
    · rw [tracked_iterate_fst]
      exact regular_iterate (source_regular gaps hGaps) n
    · rw [tracked_iterate_fst]
      exact LCFSContinuingRecords.source_positive gaps n

/-- The residual stack in an exact chronological observation cut is the
actual causal two-sided source state, when replay starts at an empty root. -/
theorem cut_state (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (n : ℕ) (T : ℝ)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1) :
    (LCFSObservationCut.history ((next^[n]) (LCFSTermination.sourceSample gaps)) T).1 =
      LCFSStationaryStack.current gaps T := by
  let tracked := (trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)
  have hf : tracked.1 = (next^[n]) (LCFSTermination.sourceSample gaps) := tracked_iterate_fst _ _ _
  have hc : SourceClock gaps tracked := source_clock_iterate gaps n
  have ha : Agrees gaps tracked := source_agrees gaps hGaps hStable hEmpty n
  have hb : tracked.1.1.1.2.1 ≤ T := by rw [hf]; exact hBefore
  have hn : T < (next tracked.1).1.1.2.1 := by rw [hf]; exact hAfter
  have hBracket : LCFSStationaryStack.Bracket gaps T ((tracked.2 : ℤ) - 1) := by
    constructor
    · exact hc.last_epoch.trans hb
    · rw [show (tracked.2 : ℤ) - 1 + 1 = (tracked.2 : ℤ) by omega, ← hc.next_epoch]
      exact hn.trans_le (LCFSObservationCut.next_clock_le_arrival tracked.1)
  rw [LCFSStationaryStack.current_eq hBracket, ← hf]
  change serve (Real.toNNReal (T - tracked.1.1.1.2.1)) tracked.1.1.1.1 = _
  change tracked.1.1.1.1 = _ at ha
  rw [ha, serve_add, ← Real.toNNReal_add (sub_nonneg.mpr hc.last_epoch) (sub_nonneg.mpr hb)]
  congr 2
  ring
end ButterflyQueues.LCFSSourceReplay