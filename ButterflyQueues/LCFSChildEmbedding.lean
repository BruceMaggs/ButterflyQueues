module
public import ButterflyQueues.LCFSTreeClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChildEmbedding
open LCFSEventIteration LCFSTermination

def shiftEvent (origin : ℝ) (event : ℝ × Bool) : ℝ × Bool := (origin + event.1, event.2)

/-- Embed a child's unit-job explorer above suspended older residuals,
translate its epochs, and retain the preceding global event history. -/
def liftHistory (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (history : Queue.History) : Queue.History :=
  (history.1 ++ older, origin + history.2.1, history.2.2.map (shiftEvent origin) ++ past)

def liftRaw (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (sample : Raw) : Raw := ((liftHistory older origin past sample.1.1, sample.1.2), sample.2)

theorem measurable_liftHistory (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool)) :
    Measurable (liftHistory older origin past) := by
  have hStack : Measurable (fun history : Queue.History => history.1 ++ older) := FiniteListSpace.measurable_append.comp
    ((measurable_fst : Measurable (Prod.fst : Queue.History → LCFSResidualStack.State)).prodMk measurable_const)
  have hTime : Measurable (fun history : Queue.History => origin + history.2.1) :=
    measurable_const.add measurable_snd.fst
  have hEvents : Measurable (fun history : Queue.History => history.2.2.map (shiftEvent origin)) :=
    FiniteListSpace.measurable_map _ measurable_snd.snd _
      ((measurable_const.add measurable_snd.fst).prodMk measurable_snd.snd)
  exact hStack.prodMk (hTime.prodMk
    (FiniteListSpace.measurable_append.comp (hEvents.prodMk measurable_const)))

theorem measurable_liftRaw (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool)) :
    Measurable (liftRaw older origin past) :=
  (((measurable_liftHistory older origin past).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd

theorem threshold_lift (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (sample : Raw) (hLive : ¬ done sample) :
    Queue.threshold (liftRaw older origin past sample).1.1 = Queue.threshold sample.1.1 := by
  have hNonempty : sample.1.1.1 ≠ [] := by
    intro he
    exact hLive (by change sample.1.1.1.length = 0; rw [he]; rfl)
  obtain ⟨r, residuals, he⟩ := List.exists_cons_of_ne_nil hNonempty
  simp only [liftRaw, liftHistory, Queue.threshold, he, List.cons_append,
    LCFSClockRestart.serviceThreshold, List.getElem?_cons_zero, Option.getD_some]

theorem live_lift (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (sample : Raw) (hLive : ¬ done sample) : ¬ done (liftRaw older origin past sample) := by
  change ¬ (sample.1.1.1 ++ older).length = 0
  have hLength : sample.1.1.1.length ≠ 0 := hLive
  simp only [List.length_append]
  omega

theorem arrival_append (front older : LCFSResidualStack.State) (gap : ℝ) (hg : 0 ≤ gap)
    (hb : gap < LCFSClockRestart.serviceThreshold front) :
    LCFSClockRestart.arrivalUpdate (front ++ older, gap) =
      LCFSClockRestart.arrivalUpdate (front, gap) ++ older := by
  have hWork : Real.toNNReal gap < front.sum := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hg]
    exact hb.trans_le (head_le_work front)
  exact LCFSResidualStack.arrive_append_of_lt _ _ _ hWork

theorem next_lift (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (sample : Raw) (hLive : ¬ done sample) (hGap : 0 ≤ sample.2) :
    next (liftRaw older origin past sample) = liftRaw older origin past (next sample) := by
  classical
  have hGlobal := live_lift older origin past sample hLive
  have hThreshold := threshold_lift older origin past sample hLive
  have hClock : (liftRaw older origin past sample).2 = sample.2 := rfl
  unfold next
  rw [ite_eq_right hGlobal, ite_eq_right hLive, hThreshold, hClock]
  split_ifs with hArrival
  · simp only [eventMap, ↓reduceIte, arrivalStep, swapLast, Function.comp_apply]
    simp only [liftRaw, liftHistory, Queue.arrive, List.map_cons, List.cons_append, shiftEvent]
    rw [arrival_append _ _ _ hGap hArrival]
    simp only [add_assoc]
  · have hNonempty : sample.1.1.1 ≠ [] := by
      intro he; exact hLive (by change sample.1.1.1.length = 0; rw [he]; rfl)
    obtain ⟨r, residuals, he⟩ := List.exists_cons_of_ne_nil hNonempty
    simp only [eventMap, Bool.false_eq_true, ↓reduceIte, completeStep]
    simp only [liftRaw, liftHistory, Queue.complete, List.map_cons, List.cons_append, shiftEvent]
    have hHead : Queue.threshold (liftHistory older origin past sample.1.1) = Queue.threshold sample.1.1 := hThreshold
    change Queue.threshold (sample.1.1.1 ++ older, origin + sample.1.1.2.1,
      sample.1.1.2.2.map (shiftEvent origin) ++ past) = Queue.threshold sample.1.1 at hHead
    rw [hHead]
    simp only [he, List.cons_append, List.drop_succ_cons, List.drop_zero, add_assoc]

theorem iterate_lift (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (sample : Raw) (n : ℕ) (hLive : ∀ k < n, ¬ done ((next^[k]) sample))
    (hGap : ∀ k < n, 0 ≤ ((next^[k]) sample).2) :
    (next^[n]) (liftRaw older origin past sample) = liftRaw older origin past ((next^[n]) sample) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk => hLive k (by omega)) (fun k hk => hGap k (by omega)),
      next_lift older origin past _ (hLive n (by omega)) (hGap n (by omega)), Function.iterate_succ_apply']

theorem returned_source_lift (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    (next^[returnIndex (sourceSample gaps)]) (liftRaw older origin past (sourceSample gaps)) =
      liftRaw older origin past (returned (sourceSample gaps)) := by
  apply iterate_lift
  · obtain ⟨n, hn, _⟩ := source_busy_terminates gaps hExists
    exact (returnIndex_spec ⟨n, hn⟩).2
  · intro k _
    exact LCFSPacketLifetime.source_gap_nonneg gaps hExists k

/-- The actual global queue, observed exactly when the embedded child's
busy period returns, has the lifted stopped-law distribution. -/
theorem embedded_source_return_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool)) :
    (EquilibriumExponential.gapProcessLaw rate).map (fun gaps =>
      (next^[returnIndex (sourceSample gaps)]) (liftRaw older origin past (sourceSample gaps))) =
      (returnedLaw (rate : ℝ)).map (liftRaw older origin past) := by
  rw [← returnedLaw_from_source hr, Measure.map_map (measurable_liftRaw older origin past)
    (measurable_returned.comp (sourceSample_preserving hr).measurable)]
  apply Measure.map_congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
  exact returned_source_lift older origin past gaps (hg 0)

/-- Full joint child-return restart in the presence of suspended older
jobs and an arbitrary fixed preceding history. The entire lifted child
history has its actual stopped law; the unused tail and residual gap are
independent with their original laws. -/
theorem lifted_return_joint_law {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1)
    (older : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool)) :
    (returnedLaw rate).map (liftRaw older origin past) =
      source rate ((stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
        (Measure.dirac Queue.initial)).map (liftHistory older origin past)) := by
  let μ := stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
    (Measure.dirac Queue.initial)
  have : IsProbabilityMeasure μ := LCFSStoppedLaw.stoppedHistoryLaw_probability hr hRate
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hp : MeasurePreserving (liftHistory older origin past) μ (μ.map (liftHistory older origin past)) :=
    ⟨measurable_liftHistory older origin past, rfl⟩
  have hProduct := (hp.prod (MeasurePreserving.id (tailLaw rate))).prod
    (MeasurePreserving.id (expMeasure rate))
  rw [LCFSStoppedLaw.returned_joint_law hr hRate]
  exact hProduct.map_eq

end ButterflyQueues.LCFSChildEmbedding
