module
public import ButterflyQueues.LCFSParserProcess

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParserChildProcess
open LCFSEventIteration LCFSTreeParser LCFSParserProcess

def embedRun (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Run) : Run :=
  (((sample.1.1.1 ++ residuals,
    LCFSChildTreeEmbedding.embed birth parent older roots origin sample.1.1.2), sample.1.2), sample.2)

theorem embed_clock (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) (child : LCFSTreeParser.State) :
    (LCFSChildTreeEmbedding.embed birth parent older roots origin child).1 = origin + child.1 := by
  unfold LCFSChildTreeEmbedding.embed
  split_ifs <;> rfl

theorem next_embed (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Run)
    (hLive : sample.1.1 ∉ terminal) (hFrames : sample.1.1.2.2.1 ≠ []) (hGap : 0 ≤ sample.2) :
    next (embedRun residuals birth parent older roots origin sample) =
      embedRun residuals birth parent older roots origin (next sample) := by
  classical
  have hNonempty : sample.1.1.1 ≠ [] := by
    intro he; exact hLive (by change sample.1.1.1.length = 0; rw [he]; rfl)
  obtain ⟨r, rest, hr⟩ := List.exists_cons_of_ne_nil hNonempty
  have hGlobal : (embedRun residuals birth parent older roots origin sample).1.1 ∉ terminal := by
    change ¬ (sample.1.1.1 ++ residuals).length = 0
    rw [hr]; simp
  have hThreshold : threshold (embedRun residuals birth parent older roots origin sample).1.1 =
      threshold sample.1.1 := by
    simp only [threshold, embedRun, hr, List.cons_append, LCFSClockRestart.serviceThreshold,
      List.getElem?_cons_zero, Option.getD_some]
  have hService : LCFSClockRestart.serviceThreshold (sample.1.1.1 ++ residuals) =
      LCFSClockRestart.serviceThreshold sample.1.1.1 := by
    rw [hr]; rfl
  have hClock : (embedRun residuals birth parent older roots origin sample).2 = sample.2 := rfl
  unfold next
  rw [ite_eq_right hGlobal, ite_eq_right hLive, hThreshold, hClock]
  split_ifs with ha
  · have hTree := LCFSChildTreeEmbedding.consume_embed birth parent older roots origin sample.1.1.2
      (sample.1.1.2.1 + sample.2, true) hFrames
    simp only [LCFSChildEmbedding.shiftEvent] at hTree
    simp only [eventMap, ↓reduceIte, arrivalStep, swapLast, Function.comp_apply, embedRun, LCFSParserProcess.arrive, embed_clock]
    rw [LCFSChildEmbedding.arrival_append _ _ _ hGap ha]
    simp only [add_assoc]
    rw [hTree]
  · have hTree := LCFSChildTreeEmbedding.consume_embed birth parent older roots origin sample.1.1.2
      (sample.1.1.2.1 + threshold sample.1.1, false) hFrames
    simp only [LCFSChildEmbedding.shiftEvent, threshold] at hTree
    simp only [eventMap, Bool.false_eq_true, ↓reduceIte, completeStep, embedRun, complete, threshold,
      hService, embed_clock, add_assoc]
    rw [hTree]
    simp only [hr, List.cons_append, List.drop_succ_cons, List.drop_zero]

theorem iterate_embed (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Run) (n : ℕ)
    (hLive : ∀ k < n, ((next^[k]) sample).1.1 ∉ terminal)
    (hFrames : ∀ k < n, ((next^[k]) sample).1.1.2.2.1 ≠ [])
    (hGap : ∀ k < n, 0 ≤ ((next^[k]) sample).2) :
    (next^[n]) (embedRun residuals birth parent older roots origin sample) =
      embedRun residuals birth parent older roots origin ((next^[n]) sample) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun k hk => hLive k (by omega))
      (fun k hk => hFrames k (by omega)) (fun k hk => hGap k (by omega)),
      next_embed residuals birth parent older roots origin _ (hLive n (by omega))
        (hFrames n (by omega)) (hGap n (by omega)), Function.iterate_succ_apply']

def startState (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) : LCFSParserProcess.State :=
  (1 :: residuals, origin, fresh birth :: parent :: older, roots)

def startInput (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Run) : Run :=
  ((startState residuals birth parent older roots origin, sample.1.2), sample.2)

theorem start_eq_embed (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Run)
    (hInitial : sample.1.1 = initial) :
    startInput residuals birth parent older roots origin sample =
      embedRun residuals birth parent older roots origin sample := by
  simp only [startInput, embedRun, hInitial, initial, projectHistory, LCFSTreeClock.ofHistory,
    Queue.initial, parse, consume, ↓reduceIte, empty, LCFSTreeParser.arrive, List.length_nil,
    LCFSChildTreeEmbedding.embed, LCFSChildTreeEmbedding.rebase, LCFSChildTreeEmbedding.withBirth,
    fresh, List.length_cons, Nat.succ_ne_zero, List.cons_append, List.nil_append, add_zero]
  rfl

def returnContext (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Run) : Run :=
  (next^[returnIndex sample]) (startInput residuals birth parent older roots origin sample)

theorem measurable_returnContext (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) :
    Measurable (returnContext residuals birth parent older roots origin) := by
  have hStart : Measurable (startInput residuals birth parent older roots origin) :=
    (measurable_const.prodMk measurable_fst.snd).prodMk measurable_snd
  exact FiniteListSpace.measurable_eval _ (fun n => (measurable_next.iterate n).comp hStart)
    returnIndex measurable_returnIndex

def resumed (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (tree : LCFSBusyTree.Tree) :
    LCFSParserProcess.State :=
  (residuals, LCFSChildReturnLaw.resumed birth parent older roots origin tree)

def resumeObservation (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Sample LCFSBusyTree.Tree) : Run :=
  ((resumed residuals birth parent older roots origin sample.1.1, sample.1.2), sample.2)

theorem measurable_resumed (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) :
    Measurable (resumed residuals birth parent older roots origin) :=
  measurable_const.prodMk (LCFSChildReturnLaw.measurable_resumed birth parent older roots origin)

theorem measurable_resumeObservation (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) :
    Measurable (resumeObservation residuals birth parent older roots origin) :=
  ((((measurable_resumed residuals birth parent older roots origin).comp measurable_fst.fst).prodMk
    measurable_fst.snd).prodMk measurable_snd)

theorem embed_returned_source (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    embedRun residuals birth parent older roots origin
      (project (LCFSTermination.returned (LCFSTermination.sourceSample gaps))) =
      resumeObservation residuals birth parent older roots origin
        (LCFSChildReturnLaw.observeChild (LCFSTermination.returned (LCFSTermination.sourceSample gaps))) := by
  let history := (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1
  let tree := LCFSParsedTree.root history
  obtain ⟨n, hn, _⟩ := LCFSTermination.source_busy_terminates gaps hExists
  have hNil : history.1 = [] :=
    List.length_eq_zero_iff.mp (LCFSTermination.returnIndex_spec ⟨n, hn⟩).1
  have hEmpty := LCFSTreeClock.returned_source_frames_empty gaps hExists
  have hRoot := (LCFSParsedTree.returned_single_tree gaps hExists).1
  have hCount := (LCFSParsedTree.returned_single_tree gaps hExists).2
  change LCFSBusyTree.count tree = _ at hCount
  have hClock := (LCFSTreeClock.source_matches gaps hExists
    (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))).clock
  change (LCFSTreeClock.ofHistory history).1 = history.2.1 at hClock
  have hEnd : history.2.1 = (LCFSBusyTree.count tree : ℝ) := by
    rw [LCFSTermination.returned_source_time gaps hExists, LCFSSourcePaths.departure,
      BilateralRenewal.anchor_zero, zero_add, hCount]
  change (((history.1 ++ residuals, LCFSChildTreeEmbedding.embed birth parent older roots origin
    (LCFSTreeClock.ofHistory history)), _), _) = _
  rw [hNil, List.nil_append, LCFSChildTreeEmbedding.embed_return birth parent older roots origin _ tree hEmpty hRoot,
    hClock, hEnd]
  rfl

theorem returned_context_source (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    returnContext residuals birth parent older roots origin (project (LCFSTermination.sourceSample gaps)) =
      resumeObservation residuals birth parent older roots origin
        (LCFSChildReturnLaw.observeChild (LCFSTermination.returned (LCFSTermination.sourceSample gaps))) := by
  let sample := LCFSTermination.sourceSample gaps
  let stop := LCFSTermination.returnIndex sample
  obtain ⟨n, hn, _⟩ := LCFSTermination.source_busy_terminates gaps hExists
  have hLiveRaw := (LCFSTermination.returnIndex_spec ⟨n, hn⟩).2
  have hLive : ∀ k < stop, ((next^[k]) (project sample)).1.1 ∉ terminal := by
    intro k hk
    rw [← project_source_iterate gaps hExists k, terminal_project]
    exact hLiveRaw k hk
  have hFrames : ∀ k < stop, ((next^[k]) (project sample)).1.1.2.2.1 ≠ [] := by
    intro k hk hEmpty
    have hLength := LCFSTreeClock.service_length _ _ (LCFSTreeClock.source_matches gaps hExists k).service
    rw [← project_source_iterate gaps hExists k] at hEmpty
    change (LCFSTreeClock.ofHistory ((LCFSTermination.next^[k]) sample).1.1).2.1 = [] at hEmpty
    rw [hEmpty] at hLength
    exact hLiveRaw k hk hLength.symm
  have hGap : ∀ k < stop, 0 ≤ ((next^[k]) (project sample)).2 := by
    intro k hk
    rw [← project_source_iterate gaps hExists k]
    exact LCFSPacketLifetime.source_gap_nonneg gaps hExists k
  unfold returnContext
  rw [start_eq_embed residuals birth parent older roots origin _ rfl, source_returnIndex gaps hExists,
    iterate_embed residuals birth parent older roots origin _ stop hLive hFrames hGap,
    ← project_source_iterate gaps hExists stop]
  exact embed_returned_source residuals birth parent older roots origin gaps hExists

/-- Concrete child-return kernel for the history-free parser process.
All suspended residuals are retained, and no witness old event list is
required. The next gap and unused tail are independent of the child tree. -/
theorem return_context_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (residuals : LCFSResidualStack.State) (birth : unitInterval) (parent : Frame)
    (older : List Frame) (roots : List LCFSBusyTree.Tree) (origin : ℝ) :
    (source (rate : ℝ) (Measure.dirac initial)).map (returnContext residuals birth parent older roots origin) =
      source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map (resumed residuals birth parent older roots origin)) := by
  have hUnit := (project_source_preserving (show (0 : ℝ) < rate from hr)).comp
    (LCFSTermination.sourceSample_preserving hr)
  have hReturn : Measurable (LCFSTermination.returned ∘ LCFSTermination.sourceSample) :=
    LCFSTermination.measurable_returned.comp (LCFSTermination.sourceSample_preserving hr).measurable
  have hChild : (EquilibriumExponential.gapProcessLaw rate).map
      (LCFSChildReturnLaw.observeChild ∘ (LCFSTermination.returned ∘ LCFSTermination.sourceSample)) =
      source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)) := by
    rw [← Measure.map_map LCFSChildReturnLaw.measurable_observeChild hReturn,
      LCFSTermination.returnedLaw_from_source hr]
    exact LCFSParsedTree.restart_joint_law hr hRate
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  have hp : MeasurePreserving (resumed residuals birth parent older roots origin) (LCFSParsedTree.law (rate : ℝ))
      ((LCFSParsedTree.law (rate : ℝ)).map (resumed residuals birth parent older roots origin)) :=
    ⟨measurable_resumed residuals birth parent older roots origin, rfl⟩
  have hProduct := (hp.prod (MeasurePreserving.id (tailLaw (rate : ℝ)))).prod
    (MeasurePreserving.id (expMeasure (rate : ℝ)))
  rw [← hUnit.map_eq, Measure.map_map (measurable_returnContext residuals birth parent older roots origin) hUnit.measurable]
  calc
    _ = (EquilibriumExponential.gapProcessLaw rate).map
        (resumeObservation residuals birth parent older roots origin ∘
          (LCFSChildReturnLaw.observeChild ∘ (LCFSTermination.returned ∘ LCFSTermination.sourceSample))) := by
      apply Measure.map_congr
      filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
      exact returned_context_source residuals birth parent older roots origin gaps (hg 0)
    _ = (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ))).map
        (resumeObservation residuals birth parent older roots origin) := by
      rw [← Measure.map_map (measurable_resumeObservation residuals birth parent older roots origin)
        (LCFSChildReturnLaw.measurable_observeChild.comp hReturn), hChild]
    _ = _ := hProduct.map_eq

end ButterflyQueues.LCFSParserChildProcess
