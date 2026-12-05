module
public import ButterflyQueues.LCFSTreeParser

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTreeClock
open LCFSEventIteration LCFSTreeParser

/-- Every pending parser frame measures exactly the unit work already
received by the corresponding actual residual-stack packet. -/
def ServiceMatches : List Frame → LCFSResidualStack.State → Prop
  | [], [] => True
  | frame :: frames, residual :: residuals =>
      ((residual : ℝ) = 1 - frame.2.1 ∧ 0 ≤ frame.2.1) ∧ ServiceMatches frames residuals
  | _, _ => False

theorem service_length (frames : List Frame) (residuals : LCFSResidualStack.State)
    (h : ServiceMatches frames residuals) : frames.length = residuals.length := by
  induction frames generalizing residuals with
  | nil => cases residuals with
    | nil => rfl
    | cons r rs => exact False.elim h
  | cons frame frames ih => cases residuals with
    | nil => exact False.elim h
    | cons r rs => simp only [List.length_cons]; rw [ih rs h.2]

/-- On genuine nonnegative elapsed service before a completion, clipping
is inactive and the recorded interruption mark is the actual own-service
clock. In particular every such mark is strictly below one. -/
theorem interruption_mark_exact (frame : Frame) (residual : ℝ≥0) (gap : ℝ)
    (h : (residual : ℝ) = 1 - frame.2.1) (hWork : 0 ≤ frame.2.1)
    (hGap : 0 ≤ gap) (hBefore : gap < (residual : ℝ)) :
    (clipMark (frame.2.1 + gap) : ℝ) = frame.2.1 + gap ∧
      0 ≤ frame.2.1 + gap ∧ frame.2.1 + gap < 1 := by
  have hLower : 0 ≤ frame.2.1 + gap := add_nonneg hWork hGap
  have hUpper : frame.2.1 + gap < 1 := by linarith
  exact ⟨clipMark_eq _ ⟨hLower, hUpper.le⟩, hLower, hUpper⟩

theorem service_arrive (frames : List Frame) (residuals : LCFSResidualStack.State)
    (gap : ℝ) (h : ServiceMatches frames residuals) (hGap : 0 ≤ gap)
    (hBefore : gap < LCFSClockRestart.serviceThreshold residuals) :
    ServiceMatches (LCFSTreeParser.arrive gap frames)
      (LCFSClockRestart.arrivalUpdate (residuals, gap)) := by
  cases residuals with
  | nil =>
    change gap < (0 : ℝ) at hBefore
    linarith
  | cons r residuals =>
    cases frames with
    | nil => exact False.elim h
    | cons frame frames =>
      rw [arrive_parent, LCFSClockRestart.preemption_stack hGap hBefore]
      simp only [List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero]
      have hLe : Real.toNNReal gap ≤ r := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hGap]
        exact hBefore.le
      constructor
      · exact ⟨by simp [fresh], le_rfl⟩
      · constructor
        · constructor
          · simp only [NNReal.coe_sub hLe, Real.coe_toNNReal _ hGap]
            have hr := h.1.1
            linarith
          · exact add_nonneg h.1.2 hGap
        · exact h.2

theorem service_close (frames : List Frame) (roots : List LCFSBusyTree.Tree)
    (residuals : LCFSResidualStack.State) (h : ServiceMatches frames residuals) :
    ServiceMatches (close frames roots).1 (residuals.drop 1) := by
  cases frames with
  | nil => cases residuals with
    | nil => trivial
    | cons r rs => exact False.elim h
  | cons frame frames => cases residuals with
    | nil => exact False.elim h
    | cons r rs =>
      cases frames with
      | nil => simpa only [close_root, List.drop_succ_cons, List.drop_zero] using h.2
      | cons parent frames =>
        cases rs with
        | nil => exact False.elim h.2
        | cons s rs =>
          simpa only [close_child, List.drop_succ_cons, List.drop_zero, ServiceMatches] using h.2

def ofHistory (history : Queue.History) : LCFSTreeParser.State := parse history.2.2

theorem measurable_ofHistory : Measurable ofHistory :=
  measurable_parse.comp measurable_snd.snd

theorem next_arrival (sample : LCFSTermination.Raw)
    (hDone : ¬ LCFSTermination.done sample)
    (hArrival : sample.2 < Queue.threshold sample.1.1) :
    ofHistory (LCFSTermination.next sample).1.1 =
      consume (sample.1.1.2.1 + sample.2, true) (ofHistory sample.1.1) := by
  simp only [LCFSTermination.next, hDone, hArrival, ↓reduceIte,
    eventMap, arrivalStep, swapLast, Function.comp_apply, Queue.arrive, ofHistory, parse]

theorem next_completion (sample : LCFSTermination.Raw)
    (hDone : ¬ LCFSTermination.done sample)
    (hArrival : ¬ sample.2 < Queue.threshold sample.1.1) :
    ofHistory (LCFSTermination.next sample).1.1 =
      consume (sample.1.1.2.1 + Queue.threshold sample.1.1, false) (ofHistory sample.1.1) := by
  simp only [LCFSTermination.next, hDone, hArrival, ↓reduceIte,
    eventMap, Bool.false_eq_true, completeStep, Queue.complete, ofHistory, parse]

structure Matches (history : Queue.History) : Prop where
  clock : (ofHistory history).1 = history.2.1
  service : ServiceMatches (ofHistory history).2.1 history.1

theorem matches_initial : Matches Queue.initial := by
  constructor
  · rfl
  · change ((1 : ℝ) = 1 - 0 ∧ 0 ≤ (0 : ℝ)) ∧ True
    norm_num

theorem matches_next (sample : LCFSTermination.Raw) (h : Matches sample.1.1)
    (hGap : 0 ≤ sample.2) : Matches (LCFSTermination.next sample).1.1 := by
  classical
  by_cases hd : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, hd, ↓reduceIte] using h
  · by_cases ha : sample.2 < Queue.threshold sample.1.1
    · have hp := next_arrival sample hd ha
      have hTime : (LCFSTermination.next sample).1.1.2.1 = sample.1.1.2.1 + sample.2 := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap, arrivalStep,
          swapLast, Function.comp_apply, Queue.arrive]
      have hStack : (LCFSTermination.next sample).1.1.1 =
          LCFSClockRestart.arrivalUpdate (sample.1.1.1, sample.2) := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap, arrivalStep,
          swapLast, Function.comp_apply, Queue.arrive]
      constructor
      · rw [hp, hTime]; rfl
      · rw [hp, hStack]
        simp only [consume, ↓reduceIte, h.clock, add_sub_cancel_left]
        exact service_arrive _ _ sample.2 h.service hGap ha
    · have hp := next_completion sample hd ha
      have hTime : (LCFSTermination.next sample).1.1.2.1 =
          sample.1.1.2.1 + Queue.threshold sample.1.1 := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap,
          Bool.false_eq_true, completeStep, Queue.complete]
      have hStack : (LCFSTermination.next sample).1.1.1 = sample.1.1.1.drop 1 := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap,
          Bool.false_eq_true, completeStep, Queue.complete]
      constructor
      · rw [hp, hTime]; rfl
      · rw [hp, hStack]
        exact service_close _ _ _ h.service

theorem source_matches (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    Matches ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  induction n with
  | zero => exact matches_initial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact matches_next _ ih (LCFSPacketLifetime.source_gap_nonneg gaps hExists n)

theorem returned_source_frames_empty (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    (ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1 = [] := by
  apply List.length_eq_zero_iff.mp
  have h := (source_matches gaps hExists (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))).service
  change ServiceMatches (ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1
    (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.1 at h
  rw [service_length _ _ h]
  obtain ⟨n, hn, _⟩ := LCFSTermination.source_busy_terminates gaps hExists
  exact (LCFSTermination.returnIndex_spec ⟨n, hn⟩).1

end ButterflyQueues.LCFSTreeClock
