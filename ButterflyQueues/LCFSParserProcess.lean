module
public import ButterflyQueues.LCFSChildReturnLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParserProcess
open LCFSEventIteration

/-- Residual work and the complete partial-tree parser state determine
all future events; the old event list is not needed to evolve them. -/
abbrev State := LCFSResidualStack.State × LCFSTreeParser.State
abbrev Run := Sample State

def threshold (state : State) : ℝ := LCFSClockRestart.serviceThreshold state.1
def terminal : Set State := {state | state.1.length = 0}

def complete (state : State) : State :=
  (state.1.drop 1, LCFSTreeParser.consume (state.2.1 + threshold state, false) state.2)

def arrive (pair : State × ℝ) : State :=
  (LCFSClockRestart.arrivalUpdate (pair.1.1, pair.2),
    LCFSTreeParser.consume (pair.1.2.1 + pair.2, true) pair.1.2)

def next (sample : Run) : Run := by
  classical
  exact if sample.1.1 ∈ terminal then sample
    else if sample.2 < threshold sample.1.1 then eventMap threshold complete arrive true sample
    else eventMap threshold complete arrive false sample

theorem measurable_threshold : Measurable threshold := LCFSClockRestart.measurable_serviceThreshold.comp measurable_fst
theorem threshold_nonneg (state : State) : 0 ≤ threshold state := LCFSClockRestart.serviceThreshold_nonneg _
theorem measurableSet_terminal : MeasurableSet terminal :=
  measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_fst) measurable_const

theorem measurable_complete : Measurable complete :=
  ((FiniteListSpace.measurable_drop 1).comp measurable_fst).prodMk
    (LCFSTreeParser.measurable_consume.comp
      (((measurable_snd.fst.add measurable_threshold).prodMk measurable_const).prodMk measurable_snd))

theorem measurable_arrive : Measurable arrive :=
  (LCFSClockRestart.measurable_arrivalUpdate.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (LCFSTreeParser.measurable_consume.comp
      (((measurable_fst.snd.fst.add measurable_snd).prodMk measurable_const).prodMk measurable_fst.snd))

theorem measurable_next : Measurable next := by
  classical
  have ht : Measurable (fun sample : Run => threshold sample.1.1) :=
    measurable_threshold.comp measurable_fst.fst
  have ha : Measurable (fun sample : Run =>
      ((arrive (sample.1.1, sample.2), fun k => sample.1.2 (k + 1)), sample.1.2 0)) :=
    (((measurable_arrive.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).comp measurable_fst.snd))).prodMk
        ((measurable_pi_apply 0).comp measurable_fst.snd))
  have hd : Measurable (fun sample : Run =>
      ((complete sample.1.1, sample.1.2), sample.2 - threshold sample.1.1)) :=
    ((measurable_complete.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (measurable_snd.sub ht)
  exact Measurable.ite (measurableSet_terminal.preimage measurable_fst.fst) measurable_id
    (Measurable.ite (measurableSet_lt measurable_snd ht) ha hd)

def projectHistory (history : Queue.History) : State := (history.1, LCFSTreeClock.ofHistory history)
def project (sample : LCFSTermination.Raw) : Run := ((projectHistory sample.1.1, sample.1.2), sample.2)

theorem measurable_projectHistory : Measurable projectHistory :=
  measurable_fst.prodMk LCFSTreeClock.measurable_ofHistory

theorem measurable_project : Measurable project :=
  (((measurable_projectHistory.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)

theorem terminal_project (sample : LCFSTermination.Raw) :
    (project sample).1.1 ∈ terminal ↔ LCFSTermination.done sample := Iff.rfl

/-- This projection is sufficient for the concrete queue's next event,
including the parser update and all unused input coordinates. -/
theorem project_next (sample : LCFSTermination.Raw)
    (hClock : (LCFSTreeClock.ofHistory sample.1.1).1 = sample.1.1.2.1) :
    project (LCFSTermination.next sample) = next (project sample) := by
  classical
  unfold next
  rw [terminal_project]
  by_cases hd : LCFSTermination.done sample
  · simp only [hd, ↓reduceIte, LCFSTermination.next]
  · rw [ite_eq_right hd]
    have ht : threshold (project sample).1.1 = Queue.threshold sample.1.1 := rfl
    have hg : (project sample).2 = sample.2 := rfl
    rw [ht, hg]
    by_cases ha : sample.2 < Queue.threshold sample.1.1
    · have hp := LCFSTreeClock.next_arrival sample hd ha
      have hp' : LCFSTreeClock.ofHistory (Queue.arrive (sample.1.1, sample.2)) =
          LCFSTreeParser.consume (sample.1.1.2.1 + sample.2, true) (LCFSTreeClock.ofHistory sample.1.1) := by
        simpa only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap, arrivalStep,
          swapLast, Function.comp_apply] using hp
      simp only [ha, ↓reduceIte, LCFSTermination.next, hd, eventMap, arrivalStep, swapLast,
        Function.comp_apply, project, projectHistory, arrive, hp', hClock]
      rfl
    · have hp := LCFSTreeClock.next_completion sample hd ha
      have hp' : LCFSTreeClock.ofHistory (Queue.complete sample.1.1) =
          LCFSTreeParser.consume (sample.1.1.2.1 + Queue.threshold sample.1.1, false)
            (LCFSTreeClock.ofHistory sample.1.1) := by
        simpa only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap, Bool.false_eq_true,
          completeStep] using hp
      simp only [ha, ↓reduceIte, LCFSTermination.next, hd, eventMap, Bool.false_eq_true,
        completeStep, project, projectHistory, complete, threshold, hp', hClock]
      rfl

theorem clock_next (sample : LCFSTermination.Raw)
    (hClock : (LCFSTreeClock.ofHistory sample.1.1).1 = sample.1.1.2.1) :
    (LCFSTreeClock.ofHistory (LCFSTermination.next sample).1.1).1 =
      (LCFSTermination.next sample).1.1.2.1 := by
  classical
  by_cases hd : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, hd, ↓reduceIte] using hClock
  · by_cases ha : sample.2 < Queue.threshold sample.1.1
    · rw [LCFSTreeClock.next_arrival sample hd ha]
      simp only [LCFSTreeParser.consume, ↓reduceIte, LCFSTermination.next, hd, ha,
        eventMap, arrivalStep, swapLast, Function.comp_apply, Queue.arrive]
    · rw [LCFSTreeClock.next_completion sample hd ha]
      simp only [LCFSTreeParser.consume, Bool.false_eq_true, ↓reduceIte, LCFSTermination.next, hd, ha,
        eventMap, completeStep, Queue.complete]

theorem clock_iterate (sample : LCFSTermination.Raw)
    (hClock : (LCFSTreeClock.ofHistory sample.1.1).1 = sample.1.1.2.1) (n : ℕ) :
    (LCFSTreeClock.ofHistory ((LCFSTermination.next^[n]) sample).1.1).1 =
      ((LCFSTermination.next^[n]) sample).1.1.2.1 := by
  induction n with
  | zero => exact hClock
  | succ n ih => rw [Function.iterate_succ_apply']; exact clock_next _ ih

theorem project_iterate (sample : LCFSTermination.Raw)
    (hClock : (LCFSTreeClock.ofHistory sample.1.1).1 = sample.1.1.2.1) (n : ℕ) :
    project ((LCFSTermination.next^[n]) sample) = (next^[n]) (project sample) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', project_next _ (clock_iterate sample hClock n), ih,
      Function.iterate_succ_apply']

theorem project_source_iterate (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    project ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)) =
      (next^[n]) (project (LCFSTermination.sourceSample gaps)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', project_next _ (LCFSTreeClock.source_matches gaps hExists n).clock,
      ih, Function.iterate_succ_apply']

def returnIndex (sample : Run) : ℕ := Nat.nth (fun n => ((next^[n]) sample).1.1 ∈ terminal) 0
def returned (sample : Run) : Run := (next^[returnIndex sample]) sample

theorem measurable_returnIndex : Measurable returnIndex :=
  BilateralSelection.measurable_nth _ (fun n => measurableSet_terminal.preimage
    (measurable_fst.fst.comp (measurable_next.iterate n))) 0

theorem measurable_returned : Measurable returned :=
  FiniteListSpace.measurable_eval (fun sample : Run => fun n => (next^[n]) sample)
    (fun n => measurable_next.iterate n) returnIndex measurable_returnIndex

theorem returnIndex_project (sample : LCFSTermination.Raw)
    (hClock : (LCFSTreeClock.ofHistory sample.1.1).1 = sample.1.1.2.1) :
    returnIndex (project sample) = LCFSTermination.returnIndex sample := by
  unfold returnIndex LCFSTermination.returnIndex
  congr 1
  funext n
  apply propext
  rw [← project_iterate sample hClock n, terminal_project]

theorem returned_project (sample : LCFSTermination.Raw)
    (hClock : (LCFSTreeClock.ofHistory sample.1.1).1 = sample.1.1.2.1) :
    project (LCFSTermination.returned sample) = returned (project sample) := by
  rw [returned, returnIndex_project sample hClock]
  exact project_iterate sample hClock _

theorem source_returnIndex (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    returnIndex (project (LCFSTermination.sourceSample gaps)) =
      LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps) := by
  unfold returnIndex LCFSTermination.returnIndex
  congr 1
  funext n
  apply propext
  rw [← project_source_iterate gaps hExists n, terminal_project]

theorem project_source_returned (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    project (LCFSTermination.returned (LCFSTermination.sourceSample gaps)) =
      returned (project (LCFSTermination.sourceSample gaps)) := by
  rw [returned, source_returnIndex gaps hExists]
  exact project_source_iterate gaps hExists _

def initial : State := projectHistory Queue.initial

theorem project_source_preserving {rate : ℝ} (hr : 0 < rate) :
    MeasurePreserving project (source rate (Measure.dirac Queue.initial)) (source rate (Measure.dirac initial)) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hp : MeasurePreserving projectHistory (Measure.dirac Queue.initial) (Measure.dirac initial) :=
    ⟨measurable_projectHistory, by rw [Measure.map_dirac' measurable_projectHistory]; rfl⟩
  exact (hp.prod (MeasurePreserving.id (tailLaw rate))).prod (MeasurePreserving.id (expMeasure rate))

def returnedLaw (rate : ℝ) : Measure Run := (source rate (Measure.dirac initial)).map returned

/-- The smaller process has the actual source-driven stopped law, not a
separately assumed queue distribution. -/
theorem projected_return_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSTermination.returnedLaw (rate : ℝ)).map project = returnedLaw (rate : ℝ) := by
  have hStart := (project_source_preserving (show (0 : ℝ) < rate from hr)).comp
    (LCFSTermination.sourceSample_preserving hr)
  have hRaw : Measurable (LCFSTermination.returned ∘ LCFSTermination.sourceSample) :=
    LCFSTermination.measurable_returned.comp (LCFSTermination.sourceSample_preserving hr).measurable
  unfold returnedLaw
  rw [← hStart.map_eq, Measure.map_map measurable_returned hStart.measurable,
    ← LCFSTermination.returnedLaw_from_source hr, Measure.map_map measurable_project hRaw]
  apply Measure.map_congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
  exact project_source_returned gaps (hg 0)

end ButterflyQueues.LCFSParserProcess
