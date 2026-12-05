module
public import ButterflyQueues.LCFSParserChildProcess

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParentReturn
open LCFSEventIteration LCFSTreeParser LCFSParserProcess

def savedResiduals (state : LCFSParserProcess.State) (gap : ℝ) : LCFSResidualStack.State :=
  (state.1[0]?.getD 0 - Real.toNNReal gap) :: state.1.drop 1

def savedParent (parent : Frame) (gap : ℝ) : Frame :=
  (parent.1, parent.2.1 + gap, parent.2.2)

def returnAfter (state : LCFSParserProcess.State) (gap : ℝ) (sample : Run) : Run :=
  (next^[returnIndex sample]) ((LCFSParserProcess.arrive (state, gap), sample.1.2), sample.2)

def resumed (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame)
    (gap : ℝ) (tree : LCFSBusyTree.Tree) : LCFSParserProcess.State :=
  LCFSParserChildProcess.resumed (savedResiduals state gap)
    (clipMark (parent.2.1 + gap)) (savedParent parent gap) older state.2.2.2
    (state.2.1 + gap) tree

theorem measurable_savedResiduals (state : LCFSParserProcess.State) :
    Measurable (savedResiduals state) :=
  FiniteListSpace.measurable_cons.comp
    ((measurable_const.sub measurable_real_toNNReal).prodMk measurable_const)

theorem measurable_returnAfter (state : LCFSParserProcess.State) :
    Measurable (fun pair : ℝ × Run => returnAfter state pair.1 pair.2) := by
  have hStart : Measurable (fun pair : ℝ × Run =>
      ((LCFSParserProcess.arrive (state, pair.1), pair.2.1.2), pair.2.2)) :=
    (((LCFSParserProcess.measurable_arrive.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd.fst.snd).prodMk measurable_snd.snd)
  exact FiniteListSpace.measurable_eval _ (fun n => (measurable_next.iterate n).comp hStart)
    _ (measurable_returnIndex.comp measurable_snd)

theorem arrive_start (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame)
    (hFrames : state.2.2.1 = parent :: older) (gap : ℝ) (hg : 0 ≤ gap)
    (hBefore : gap < threshold state) :
    LCFSParserProcess.arrive (state, gap) =
      LCFSParserChildProcess.startState (savedResiduals state gap)
        (clipMark (parent.2.1 + gap)) (savedParent parent gap) older state.2.2.2
        (state.2.1 + gap) := by
  have hStack := LCFSClockRestart.preemption_stack hg hBefore
  simp only [LCFSParserProcess.arrive, hStack, consume, ↓reduceIte,
    add_sub_cancel_left, hFrames, arrive_parent, LCFSParserChildProcess.startState,
    savedResiduals, savedParent]

theorem returnAfter_eq_context (state : LCFSParserProcess.State) (parent : Frame)
    (older : List Frame) (hFrames : state.2.2.1 = parent :: older) (gap : ℝ)
    (hg : 0 ≤ gap) (hBefore : gap < threshold state) :
    returnAfter state gap =
      LCFSParserChildProcess.returnContext (savedResiduals state gap)
        (clipMark (parent.2.1 + gap)) (savedParent parent gap) older state.2.2.2
        (state.2.1 + gap) := by
  funext sample
  unfold returnAfter LCFSParserChildProcess.returnContext LCFSParserChildProcess.startInput
  rw [arrive_start state parent older hFrames gap hg hBefore]

/-- A genuine preemption followed by its entire concrete child busy period
returns an independent actual child tree, without changing the suspended
residual work or the parent's own-service clock. -/
theorem returnAfter_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame)
    (hFrames : state.2.2.1 = parent :: older) (gap : ℝ) (hg : 0 ≤ gap)
    (hBefore : gap < threshold state) :
    (source (rate : ℝ) (Measure.dirac initial)).map (returnAfter state gap) =
      source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map
        (resumed state parent older gap)) := by
  rw [returnAfter_eq_context state parent older hFrames gap hg hBefore]
  exact LCFSParserChildProcess.return_context_law hr hRate _ _ _ _ _ _

theorem measurable_resumed (state : LCFSParserProcess.State) (parent : Frame)
    (older : List Frame) :
    Measurable (fun pair : ℝ × LCFSBusyTree.Tree => resumed state parent older pair.1 pair.2) := by
  have hWork : Measurable (fun pair : ℝ × LCFSBusyTree.Tree => parent.2.1 + pair.1) :=
    measurable_const.add measurable_fst
  have hChildren : Measurable (fun pair : ℝ × LCFSBusyTree.Tree =>
      (clipMark (parent.2.1 + pair.1), pair.2) :: parent.2.2) :=
    FiniteListSpace.measurable_cons.comp
      (((measurable_clipMark.comp hWork).prodMk measurable_snd).prodMk measurable_const)
  have hFrame : Measurable (fun pair : ℝ × LCFSBusyTree.Tree =>
      (parent.1, parent.2.1 + pair.1, (clipMark (parent.2.1 + pair.1), pair.2) :: parent.2.2)) :=
    measurable_const.prodMk (hWork.prodMk hChildren)
  have hTime : Measurable (fun pair : ℝ × LCFSBusyTree.Tree =>
      state.2.1 + pair.1 + (LCFSBusyTree.count pair.2 : ℝ)) :=
    (measurable_const.add measurable_fst).add
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        LCFSTreeMeasurable.measurable_count).comp measurable_snd)
  exact ((measurable_savedResiduals state).comp measurable_fst).prodMk
    (hTime.prodMk ((FiniteListSpace.measurable_cons.comp
      (hFrame.prodMk measurable_const)).prodMk measurable_const))

def resumeInput (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame)
    (gap : ℝ) (sample : Sample LCFSBusyTree.Tree) : Run :=
  ((resumed state parent older gap sample.1.1, sample.1.2), sample.2)

theorem measurable_resumeInput (state : LCFSParserProcess.State) (parent : Frame)
    (older : List Frame) :
    Measurable (fun pair : ℝ × Sample LCFSBusyTree.Tree =>
      resumeInput state parent older pair.1 pair.2) :=
  ((((measurable_resumed state parent older).comp
    (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
      measurable_snd.fst.snd).prodMk measurable_snd.snd)

theorem resumeInput_law {rate : ℝ≥0} (hr : 0 < rate)
    (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame) (gap : ℝ) :
    (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ))).map
      (resumeInput state parent older gap) =
      source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map
        (resumed state parent older gap)) := by
  have hState : Measurable (resumed state parent older gap) :=
    (measurable_resumed state parent older).comp (measurable_const.prodMk measurable_id)
  have hp : MeasurePreserving (resumed state parent older gap) (LCFSParsedTree.law (rate : ℝ))
      ((LCFSParsedTree.law (rate : ℝ)).map (resumed state parent older gap)) := ⟨hState, rfl⟩
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  exact ((hp.prod (MeasurePreserving.id (tailLaw (rate : ℝ)))).prod
    (MeasurePreserving.id (expMeasure (rate : ℝ)))).map_eq

/-- Equal fibre laws may be integrated while retaining the parameter. -/
theorem map_prod_eq_of_fibres {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) [SFinite ν] [SFinite κ]
    (f : A × B → D) (g : A × C → D) (hf : Measurable f) (hg : Measurable g)
    (hLaw : ∀ᵐ a ∂μ, ν.map (fun b => f (a, b)) = κ.map (fun c => g (a, c))) :
    (μ.prod ν).map f = (μ.prod κ).map g := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs,
    Measure.prod_apply (hf hs), Measure.prod_apply (hg hs)]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with a ha
  have h := congrArg (fun m : Measure D => m s) ha
  have hfa : Measurable (fun b => f (a, b)) := hf.comp measurable_prodMk_left
  have hga : Measurable (fun c => g (a, c)) := hg.comp measurable_prodMk_left
  rw [Measure.map_apply hfa hs, Measure.map_apply hga hs] at h
  exact h

/-- Joint parent-return law for the actual preempting exponential gap.
The gap is retained, and the replacement tree has the law of the concrete
source-driven child, not an assumed branching-tree law. -/
theorem preemption_return_joint_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame)
    (hFrames : state.2.2.1 = parent :: older) :
    (((expMeasure (rate : ℝ)).restrict (Set.Ico 0 (threshold state))).prod
      (source (rate : ℝ) (Measure.dirac initial))).map
        (fun pair => (pair.1, returnAfter state pair.1 pair.2)) =
    (((expMeasure (rate : ℝ)).restrict (Set.Ico 0 (threshold state))).prod
      (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)))).map
        (fun pair => (pair.1, resumeInput state parent older pair.1 pair.2)) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  have : IsProbabilityMeasure (source (rate : ℝ) (Measure.dirac initial)) := by
    unfold source; infer_instance
  have : IsProbabilityMeasure (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ))) := by
    unfold source; infer_instance
  apply map_prod_eq_of_fibres _ _ _ _ _
    (measurable_fst.prodMk (measurable_returnAfter state))
    (measurable_fst.prodMk (measurable_resumeInput state parent older))
  filter_upwards [ae_restrict_mem measurableSet_Ico] with gap hg
  have hReturn := returnAfter_law hr hRate state parent older hFrames gap hg.1 hg.2
  have hResume := resumeInput_law hr state parent older gap
  have hMeasReturn : Measurable (returnAfter state gap) :=
    (measurable_returnAfter state).comp (measurable_const.prodMk measurable_id)
  have hMeasResume : Measurable (resumeInput state parent older gap) :=
    (measurable_resumeInput state parent older).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ((source (rate : ℝ) (Measure.dirac initial)).map (returnAfter state gap)).map
        (Prod.mk gap) := (Measure.map_map measurable_prodMk_left hMeasReturn).symm
    _ = ((source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ))).map
        (resumeInput state parent older gap)).map (Prod.mk gap) := by rw [hReturn, hResume]
    _ = _ := Measure.map_map measurable_prodMk_left hMeasResume

def freshInput (tail : Tail) : Run :=
  ((initial, fun k => tail (k + 1)), tail 0)

theorem freshInput_preserving {rate : ℝ} (hr : 0 < rate) :
    MeasurePreserving freshInput (tailLaw rate) (source rate (Measure.dirac initial)) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hInsert : MeasurePreserving (Prod.mk initial) (tailLaw rate)
      ((Measure.dirac initial).prod (tailLaw rate)) :=
    ⟨measurable_prodMk_left, by rw [Measure.dirac_prod]⟩
  have hTailHead := (Measure.measurePreserving_swap
    (μ := expMeasure rate) (ν := tailLaw rate)).comp
      (LCFSClockRestart.head_tail_preserving (expMeasure rate))
  exact (hInsert.prod (MeasurePreserving.id (expMeasure rate))).comp hTailHead

theorem measurable_freshInput : Measurable freshInput :=
  (measurable_const.prodMk (measurable_pi_iff.mpr
    (fun k => measurable_pi_apply (k + 1)))).prodMk (measurable_pi_apply 0)

/-- Run the genuine next preemption and then precisely its child's
busy period. The stopping index is that of the fresh unit child. -/
def childReturn (sample : Run) : Run :=
  (next^[returnIndex (freshInput sample.1.2)]) (next sample)

theorem measurable_childReturn : Measurable childReturn :=
  FiniteListSpace.measurable_eval _ (fun n => (measurable_next.iterate n).comp measurable_next)
    _ (measurable_returnIndex.comp (measurable_freshInput.comp measurable_fst.snd))

theorem childReturn_eq_returnAfter (state : LCFSParserProcess.State)
    (gap : ℝ) (hg : 0 ≤ gap) (hBefore : gap < threshold state) (tail : Tail) :
    childReturn ((state, tail), gap) = returnAfter state gap (freshInput tail) := by
  have hLive : state ∉ terminal := by
    intro h
    have hZero : state.1 = [] := List.length_eq_zero_iff.mp h
    have ht : threshold state = 0 := by
      change LCFSClockRestart.serviceThreshold state.1 = 0
      rw [hZero]
      rfl
    rw [ht] at hBefore
    linarith
  simp only [childReturn, next, ite_eq_right hLive, hBefore, ↓reduceIte,
    eventMap, arrivalStep, swapLast, Function.comp_apply, returnAfter, freshInput]

/-- Actual next-event/child-return law, with the preempting gap retained.
This composes exposure of the unused iid input with the stopped child law. -/
theorem actual_preemption_return_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (state : LCFSParserProcess.State) (parent : Frame) (older : List Frame)
    (hFrames : state.2.2.1 = parent :: older) :
    (((expMeasure (rate : ℝ)).restrict (Set.Ico 0 (threshold state))).prod
      (tailLaw (rate : ℝ))).map
        (fun pair => (pair.1, childReturn ((state, pair.2), pair.1))) =
    (((expMeasure (rate : ℝ)).restrict (Set.Ico 0 (threshold state))).prod
      (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)))).map
        (fun pair => (pair.1, resumeInput state parent older pair.1 pair.2)) := by
  let μ := (expMeasure (rate : ℝ)).restrict (Set.Ico 0 (threshold state))
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hExpose := (MeasurePreserving.id μ).prod
    (freshInput_preserving (show (0 : ℝ) < rate from hr))
  have hMap : Measurable (fun pair : ℝ × Run => (pair.1, returnAfter state pair.1 pair.2)) :=
    measurable_fst.prodMk (measurable_returnAfter state)
  have hEqual : ∀ᵐ pair ∂μ.prod (tailLaw (rate : ℝ)),
      (pair.1, childReturn ((state, pair.2), pair.1)) =
        (pair.1, returnAfter state pair.1 (freshInput pair.2)) := by
    have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
    have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
    have hGap : ∀ᵐ gap ∂μ, gap ∈ Set.Ico 0 (threshold state) := ae_restrict_mem measurableSet_Ico
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hGap] with pair hg
    exact congrArg (Prod.mk pair.1)
      (childReturn_eq_returnAfter state pair.1 hg.1 hg.2 pair.2)
  calc
    _ = (μ.prod (tailLaw (rate : ℝ))).map
        (fun pair => (pair.1, returnAfter state pair.1 (freshInput pair.2))) :=
      Measure.map_congr hEqual
    _ = (μ.prod (source (rate : ℝ) (Measure.dirac initial))).map
        (fun pair => (pair.1, returnAfter state pair.1 pair.2)) := by
      rw [← hExpose.map_eq, Measure.map_map hMap hExpose.measurable]
      rfl
    _ = _ := preemption_return_joint_law hr hRate state parent older hFrames

end ButterflyQueues.LCFSParentReturn
