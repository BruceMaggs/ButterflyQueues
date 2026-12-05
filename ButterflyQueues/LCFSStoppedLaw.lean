module
public import ButterflyQueues.BinaryStoppedProcess

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSStoppedLaw
open LCFSEventIteration
open LCFSTermination (Raw)

def terminal : Set Raw := historySet Queue.terminal
def choice (sample : Raw) : Bool := if sample.2 < Queue.threshold sample.1.1 then true else false
def move (b : Bool) : Raw → Raw := eventMap Queue.threshold Queue.complete Queue.arrive b

theorem measurable_choice : Measurable choice :=
  Measurable.ite (measurableSet_lt measurable_snd (Queue.measurable_threshold.comp measurable_fst.fst))
    measurable_const measurable_const

theorem measurable_move (b : Bool) : Measurable (move b) := by
  cases b with
  | false =>
    change Measurable (fun sample : Raw =>
      ((Queue.complete sample.1.1, sample.1.2), sample.2 - Queue.threshold sample.1.1))
    exact ((Queue.measurable_complete.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (measurable_snd.sub (Queue.measurable_threshold.comp measurable_fst.fst))
  | true =>
    change Measurable (fun sample : Raw =>
      ((Queue.arrive (sample.1.1, sample.2), fun k : ℕ => sample.1.2 (k + 1)), sample.1.2 0))
    exact ((Queue.measurable_arrive.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).comp measurable_fst.snd))).prodMk
        ((measurable_pi_apply 0).comp measurable_fst.snd)

theorem step_eq_next : BinaryStoppedProcess.step terminal choice move = LCFSTermination.next := by
  classical
  funext sample
  change (if LCFSTermination.done sample then sample else move (choice sample) sample) = _
  unfold LCFSTermination.next
  by_cases hd : LCFSTermination.done sample <;>
    by_cases ha : sample.2 < Queue.threshold sample.1.1 <;>
      simp only [choice, move, hd, ha, ↓reduceIte]

theorem eventSet_eq_choice (b : Bool) : eventSet Queue.threshold b = {sample : Raw | choice sample = b} := by
  ext sample
  cases b <;> by_cases h : sample.2 < Queue.threshold sample.1.1 <;>
    simp [eventSet, swapLast, arrivalSet, ExponentialRestart.survive, choice, h, le_of_not_gt]

theorem historySet_compl : historySet Queue.terminalᶜ = terminalᶜ := rfl

theorem branch_eq (word : List Bool) (μ : Measure Raw) :
    stoppedBranch Queue.threshold Queue.complete Queue.arrive Queue.terminal word μ =
      BinaryStoppedProcess.branch terminal choice move word μ := by
  induction word generalizing μ with
  | nil => rfl
  | cons b rest ih =>
    rw [stoppedBranch, BinaryStoppedProcess.branch, ← ih]
    congr 1
    rw [stepLaw, eventSet_eq_choice, historySet_compl]
    rfl

theorem returned_eq_endpoint (word : List Bool) (sample : Raw)
    (h : sample ∈ BinaryStoppedProcess.domain terminal choice move word) :
    LCFSTermination.returned sample = BinaryStoppedProcess.endpoint move word sample := by
  have hFirst := BinaryStoppedProcess.domain_first_return terminal choice move word h
  rw [step_eq_next] at hFirst
  have hExists : ∃ n : ℕ, LCFSTermination.done ((LCFSTermination.next^[n]) sample) :=
    ⟨word.length, hFirst.1⟩
  have hReturn := LCFSTermination.returnIndex_spec hExists
  have hIndex : LCFSTermination.returnIndex sample = word.length := by
    apply le_antisymm
    · by_contra hNot
      exact hReturn.2 word.length (by omega) hFirst.1
    · by_contra hNot
      exact hFirst.2 (LCFSTermination.returnIndex sample) (by omega) hReturn.1
  rw [LCFSTermination.returned, hIndex]
  have hEndpoint := BinaryStoppedProcess.endpoint_eq_iterate terminal choice move word h
  rw [step_eq_next] at hEndpoint
  exact hEndpoint.symm

/-- The finite first-empty branch sum is exactly the pushforward by the
actual stopping map. Almost-sure termination is supplied by the concrete
exponential-source theorem, not by a branch-mass assumption. -/
theorem stoppedLaw_eq_returnedLaw {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    stoppedLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal (Measure.dirac Queue.initial) =
      LCFSTermination.returnedLaw rate := by
  unfold stoppedLaw LCFSTermination.returnedLaw
  simp_rw [branch_eq]
  apply BinaryStoppedProcess.sum_branches_eq_stopped_map terminal LCFSTermination.measurableSet_done
    choice measurable_choice move measurable_move _ LCFSTermination.returned LCFSTermination.measurable_returned
  · rw [step_eq_next]
    exact LCFSTermination.ae_terminates hr hRate
  · exact returned_eq_endpoint

theorem stoppedLaw_probability {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    IsProbabilityMeasure (stoppedLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
      (Measure.dirac Queue.initial)) := by
  rw [stoppedLaw_eq_returnedLaw hr hRate]
  exact LCFSTermination.returnedLaw_probability hr

/-- The stopped-history/future factorization now holds for the actual
stopped pushforward, not merely for an operational branch sum. -/
theorem returned_joint_law {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    LCFSTermination.returnedLaw rate =
      source rate (stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
        (Measure.dirac Queue.initial)) := by
  rw [← stoppedLaw_eq_returnedLaw hr hRate]
  exact stopped_joint_law _ hr Queue.threshold Queue.measurable_threshold
    (fun history => LCFSClockRestart.serviceThreshold_nonneg history.1)
    Queue.complete Queue.measurable_complete Queue.arrive Queue.measurable_arrive Queue.terminal

theorem returned_history_marginal {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    (LCFSTermination.returnedLaw rate).map (fun sample : Raw => sample.1.1) =
      stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal (Measure.dirac Queue.initial) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  let μ := stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal (Measure.dirac Queue.initial)
  have hEach (events : List Bool) := stopped_history_branch_sfinite (Measure.dirac Queue.initial) hr
    Queue.threshold Queue.complete Queue.arrive Queue.terminal events
  have : SFinite μ := by unfold μ stoppedHistoryLaw; infer_instance
  have hProjection : MeasurePreserving (fun sample : Raw => sample.1.1) (source rate μ) μ :=
    (measurePreserving_fst (μ := μ) (ν := tailLaw rate)).comp
      (measurePreserving_fst (μ := μ.prod (tailLaw rate)) (ν := expMeasure rate))
  rw [returned_joint_law hr hRate]
  exact hProjection.map_eq

theorem stoppedHistoryLaw_probability {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    IsProbabilityMeasure (stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
      (Measure.dirac Queue.initial)) := by
  have := LCFSTermination.returnedLaw_probability hr
  rw [← returned_history_marginal hr hRate]
  infer_instance

end ButterflyQueues.LCFSStoppedLaw
