module
public import ButterflyQueues.LCFSChildTreeEmbedding

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChildReturnLaw
open LCFSTreeParser LCFSChildEmbedding LCFSChildTreeEmbedding LCFSEventIteration LCFSTermination

def resumed (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) (tree : LCFSBusyTree.Tree) : LCFSTreeParser.State :=
  (origin + (LCFSBusyTree.count tree : ℝ), attach birth tree parent :: older, roots)

theorem measurable_resumed (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) : Measurable (resumed birth parent older roots origin) := by
  have hChildren : Measurable (fun tree : LCFSBusyTree.Tree => (birth, tree) :: parent.2.2) :=
    FiniteListSpace.measurable_cons.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hFrame : Measurable (fun tree : LCFSBusyTree.Tree => attach birth tree parent) :=
    measurable_const.prodMk (measurable_const.prodMk hChildren)
  have hTime : Measurable (fun tree : LCFSBusyTree.Tree => origin + (LCFSBusyTree.count tree : ℝ)) :=
    measurable_const.add ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp LCFSTreeMeasurable.measurable_count)
  exact hTime.prodMk ((FiniteListSpace.measurable_cons.comp (hFrame.prodMk measurable_const)).prodMk measurable_const)

def observeGlobal (sample : Raw) : Sample LCFSTreeParser.State :=
  ((LCFSTreeClock.ofHistory sample.1.1, sample.1.2), sample.2)

def observeChild (sample : Raw) : Sample LCFSBusyTree.Tree :=
  ((LCFSParsedTree.root sample.1.1, sample.1.2), sample.2)

theorem measurable_observeGlobal : Measurable observeGlobal :=
  (((LCFSTreeClock.measurable_ofHistory.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)

theorem measurable_observeChild : Measurable observeChild :=
  (((LCFSParsedTree.measurable_root.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)

def resumeObservation (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) (sample : Sample LCFSBusyTree.Tree) : Sample LCFSTreeParser.State :=
  ((resumed birth parent older roots origin sample.1.1, sample.1.2), sample.2)

theorem measurable_resumeObservation (birth : unitInterval) (parent : Frame) (older : List Frame)
    (roots : List LCFSBusyTree.Tree) (origin : ℝ) : Measurable (resumeObservation birth parent older roots origin) :=
  ((((measurable_resumed birth parent older roots origin).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)

/-- Exact joint return law of the actual source-driven child inside a
suspended parent. The resumed parser contains the actual child-tree law;
its unused iid tail and residual exponential gap are jointly independent. -/
theorem resumed_source_joint_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (residuals : LCFSResidualStack.State) (origin previous : ℝ) (past : List (ℝ × Bool))
    (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (hPast : parse past = (previous, parent :: older, roots)) :
    let birth := clipMark (parent.2.1 + (origin - previous))
    let suspended : Frame := (parent.1, parent.2.1 + (origin - previous), parent.2.2)
    (EquilibriumExponential.gapProcessLaw rate).map (fun gaps =>
      observeGlobal ((next^[returnIndex (sourceSample gaps)])
        (liftRaw residuals origin past (sourceSample gaps)))) =
      source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map (resumed birth suspended older roots origin)) := by
  let birth := clipMark (parent.2.1 + (origin - previous))
  let suspended : Frame := (parent.1, parent.2.1 + (origin - previous), parent.2.2)
  let resume := resumeObservation birth suspended older roots origin
  have hResume : Measurable resume := measurable_resumeObservation birth suspended older roots origin
  have hInput := sourceSample_preserving hr
  have hReturn : Measurable (returned ∘ sourceSample) := measurable_returned.comp hInput.measurable
  have hChild : (EquilibriumExponential.gapProcessLaw rate).map
      (observeChild ∘ (returned ∘ sourceSample)) = source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)) := by
    rw [← Measure.map_map measurable_observeChild hReturn, returnedLaw_from_source hr]
    exact LCFSParsedTree.restart_joint_law hr hRate
  have hActual : (fun gaps => observeGlobal ((next^[returnIndex (sourceSample gaps)])
      (liftRaw residuals origin past (sourceSample gaps)))) =ᵐ[EquilibriumExponential.gapProcessLaw rate]
      resume ∘ (observeChild ∘ (returned ∘ sourceSample)) := by
    filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
    have hAttach := embedded_child_tree_return residuals origin previous past parent older roots hPast gaps (hg 0)
    have hRaw := returned_source_lift residuals origin past gaps (hg 0)
    change ((LCFSTreeClock.ofHistory
      ((next^[returnIndex (sourceSample gaps)]) (liftRaw residuals origin past (sourceSample gaps))).1.1,
      ((next^[returnIndex (sourceSample gaps)]) (liftRaw residuals origin past (sourceSample gaps))).1.2),
      ((next^[returnIndex (sourceSample gaps)]) (liftRaw residuals origin past (sourceSample gaps))).2) = _
    rw [hAttach, hRaw]
    rfl
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  have hp : MeasurePreserving (resumed birth suspended older roots origin) (LCFSParsedTree.law (rate : ℝ))
      ((LCFSParsedTree.law (rate : ℝ)).map (resumed birth suspended older roots origin)) :=
    ⟨measurable_resumed birth suspended older roots origin, rfl⟩
  have hProduct := (hp.prod (MeasurePreserving.id (tailLaw (rate : ℝ)))).prod
    (MeasurePreserving.id (expMeasure (rate : ℝ)))
  change _ = source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map (resumed birth suspended older roots origin))
  calc
    _ = (EquilibriumExponential.gapProcessLaw rate).map
        (resume ∘ (observeChild ∘ (returned ∘ sourceSample))) := Measure.map_congr hActual
    _ = (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ))).map resume := by
      rw [← Measure.map_map hResume (measurable_observeChild.comp hReturn), hChild]
    _ = _ := hProduct.map_eq

def returnObservation (residuals : LCFSResidualStack.State) (origin : ℝ) (past : List (ℝ × Bool))
    (sample : Raw) : Sample LCFSTreeParser.State :=
  observeGlobal ((next^[returnIndex sample]) (liftRaw residuals origin past sample))

theorem measurable_returnObservation (residuals : LCFSResidualStack.State) (origin : ℝ)
    (past : List (ℝ × Bool)) : Measurable (returnObservation residuals origin past) :=
  FiniteListSpace.measurable_eval _ (fun n => measurable_observeGlobal.comp
    ((measurable_next.iterate n).comp (measurable_liftRaw residuals origin past)))
    returnIndex measurable_returnIndex

/-- The same concrete child-return law on the fresh unit-job source law
itself, ready to compose with an arrival restart inside a parent. -/
theorem resumed_unit_source_joint_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (residuals : LCFSResidualStack.State) (origin previous : ℝ) (past : List (ℝ × Bool))
    (parent : Frame) (older : List Frame) (roots : List LCFSBusyTree.Tree)
    (hPast : parse past = (previous, parent :: older, roots)) :
    let birth := clipMark (parent.2.1 + (origin - previous))
    let suspended : Frame := (parent.1, parent.2.1 + (origin - previous), parent.2.2)
    (source (rate : ℝ) (Measure.dirac Queue.initial)).map (returnObservation residuals origin past) =
      source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map (resumed birth suspended older roots origin)) := by
  rw [← (sourceSample_preserving hr).map_eq,
    Measure.map_map (measurable_returnObservation residuals origin past) (sourceSample_preserving hr).measurable]
  exact resumed_source_joint_law hr hRate residuals origin previous past parent older roots hPast

end ButterflyQueues.LCFSChildReturnLaw
