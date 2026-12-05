module
public import ButterflyQueues.LCFSParentReturn

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParentKernel
open LCFSEventIteration LCFSTreeParser LCFSParserProcess

def parent (state : LCFSParserProcess.State) : Frame := state.2.2.1[0]?.getD default
def older (state : LCFSParserProcess.State) : List Frame := state.2.2.1.drop 1

theorem measurable_parent : Measurable parent :=
  (FiniteListSpace.measurable_getD 0).comp measurable_snd.snd.fst

theorem measurable_older : Measurable older :=
  (FiniteListSpace.measurable_drop 1).comp measurable_snd.snd.fst

theorem frames_eq (state : LCFSParserProcess.State) (h : state.2.2.1 ≠ []) :
    state.2.2.1 = parent state :: older state := by
  cases he : state.2.2.1 with
  | nil => exact (h he).elim
  | cons p ps => simp [parent, older, he]

def resumed (pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree) : LCFSParserProcess.State :=
  LCFSParentReturn.resumed pair.1.1 (parent pair.1.1) (older pair.1.1) pair.1.2 pair.2

theorem measurable_resumed : Measurable resumed := by
  have hs : Measurable (fun pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree => pair.1.1) :=
    measurable_fst.fst
  have hp := measurable_parent.comp hs
  have hw := hp.snd.fst.add measurable_fst.snd
  have hc : Measurable (fun pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree =>
      (clipMark ((parent pair.1.1).2.1 + pair.1.2), pair.2) :: (parent pair.1.1).2.2) :=
    FiniteListSpace.measurable_cons.comp
      (((measurable_clipMark.comp hw).prodMk measurable_snd).prodMk hp.snd.snd)
  have hFrame := hp.fst.prodMk (hw.prodMk hc)
  have hTime := (hs.snd.fst.add measurable_fst.snd).add
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      LCFSTreeMeasurable.measurable_count).comp measurable_snd)
  have hResidual : Measurable (fun pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree =>
      LCFSParentReturn.savedResiduals pair.1.1 pair.1.2) :=
    FiniteListSpace.measurable_cons.comp
      ((((FiniteListSpace.measurable_getD 0).comp hs.fst).sub
        (measurable_real_toNNReal.comp measurable_fst.snd)).prodMk
          ((FiniteListSpace.measurable_drop 1).comp hs.fst))
  exact hResidual.prodMk (hTime.prodMk
    ((FiniteListSpace.measurable_cons.comp
      (hFrame.prodMk (measurable_older.comp hs))).prodMk hs.snd.snd.snd))

def resumeInput (pair : (LCFSParserProcess.State × ℝ) × Sample LCFSBusyTree.Tree) : Run :=
  ((resumed (pair.1, pair.2.1.1), pair.2.1.2), pair.2.2)

theorem measurable_resumeInput : Measurable resumeInput :=
  (((measurable_resumed.comp (measurable_fst.prodMk measurable_snd.fst.fst)).prodMk
    measurable_snd.fst.snd).prodMk measurable_snd.snd)

theorem measurable_returnAfter :
    Measurable (fun pair : (LCFSParserProcess.State × ℝ) × Run =>
      LCFSParentReturn.returnAfter pair.1.1 pair.1.2 pair.2) := by
  have hStart : Measurable (fun pair : (LCFSParserProcess.State × ℝ) × Run =>
      ((LCFSParserProcess.arrive pair.1, pair.2.1.2), pair.2.2)) :=
    (((LCFSParserProcess.measurable_arrive.comp measurable_fst).prodMk
      measurable_snd.fst.snd).prodMk measurable_snd.snd)
  exact FiniteListSpace.measurable_eval _ (fun n => (measurable_next.iterate n).comp hStart)
    _ (measurable_returnIndex.comp measurable_snd)

/-- An arbitrary finite parameter may be coupled to the queue state,
while the unused input remains independent of both parameter and tree. -/
theorem source_parameter_map {P Q S : Type*}
    [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace S]
    (μ : Measure P) (ν : Measure Q) [SFinite μ] [SFinite ν]
    {rate : ℝ} (hr : 0 < rate) (f : P × Q → S) (hf : Measurable f) :
    (μ.prod (source rate ν)).map
      (fun pair => ((f (pair.1, pair.2.1.1), pair.2.1.2), pair.2.2)) =
      source rate ((μ.prod ν).map f) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hA := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ (ν.prod (tailLaw rate)) (expMeasure rate))
  have hB := (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ ν (tailLaw rate))).prod
      (MeasurePreserving.id (expMeasure rate))
  have hF : MeasurePreserving f (μ.prod ν) ((μ.prod ν).map f) := ⟨hf, rfl⟩
  have hC := (hF.prod (MeasurePreserving.id (tailLaw rate))).prod
    (MeasurePreserving.id (expMeasure rate))
  exact (hC.comp (hB.comp hA)).map_eq

def eligible : Set (LCFSParserProcess.State × ℝ) :=
  {pair | 0 ≤ pair.2 ∧ pair.2 < threshold pair.1 ∧ pair.1.2.2.1 ≠ []}

theorem measurableSet_eligible : MeasurableSet eligible := by
  have h : MeasurableSet {pair : LCFSParserProcess.State × ℝ |
      0 ≤ pair.2 ∧ pair.2 < threshold pair.1 ∧ pair.1.2.2.1.length ≠ 0} :=
    (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd (measurable_threshold.comp measurable_fst)).inter
      ((measurableSet_eq_fun
        (FiniteListSpace.measurable_length.comp measurable_fst.snd.snd.fst) measurable_const).compl))
  simpa only [ne_eq, List.length_eq_zero_iff, eligible] using h

/-- Integrate the concrete stopped-child law over arbitrary parent states
and preempting gaps. The parameter law can include every earlier child. -/
theorem returnAfter_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure (LCFSParserProcess.State × ℝ)) [SFinite μ]
    (hEligible : ∀ᵐ pair ∂μ, pair ∈ eligible) :
    (μ.prod (source (rate : ℝ) (Measure.dirac initial))).map
      (fun pair => LCFSParentReturn.returnAfter pair.1.1 pair.1.2 pair.2) =
      source (rate : ℝ) ((μ.prod (LCFSParsedTree.law (rate : ℝ))).map resumed) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  have : IsProbabilityMeasure (source (rate : ℝ) (Measure.dirac initial)) := by
    unfold source; infer_instance
  have : IsProbabilityMeasure (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ))) := by
    unfold source; infer_instance
  calc
    _ = (μ.prod (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)))).map resumeInput := by
      apply LCFSParentReturn.map_prod_eq_of_fibres _ _ _ _ _
        measurable_returnAfter measurable_resumeInput
      filter_upwards [hEligible] with pair hp
      exact (LCFSParentReturn.returnAfter_law hr hRate pair.1 (parent pair.1) (older pair.1)
        (frames_eq pair.1 hp.2.2) pair.2 hp.1 hp.2.1).trans
          (LCFSParentReturn.resumeInput_law hr pair.1 (parent pair.1) (older pair.1) pair.2).symm
    _ = _ := source_parameter_map μ (LCFSParsedTree.law (rate : ℝ))
      (show (0 : ℝ) < rate from hr) resumed measurable_resumed

/-- Execute the actual parent preemption and child busy period for a
possibly random parent/gap pair. -/
theorem actual_return_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure (LCFSParserProcess.State × ℝ)) [SFinite μ]
    (hEligible : ∀ᵐ pair ∂μ, pair ∈ eligible) :
    (μ.prod (tailLaw (rate : ℝ))).map
      (fun pair => LCFSParentReturn.childReturn ((pair.1.1, pair.2), pair.1.2)) =
      source (rate : ℝ) ((μ.prod (LCFSParsedTree.law (rate : ℝ))).map resumed) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have hExpose := (MeasurePreserving.id μ).prod
    (LCFSParentReturn.freshInput_preserving (show (0 : ℝ) < rate from hr))
  have hEqual : ∀ᵐ pair ∂μ.prod (tailLaw (rate : ℝ)),
      LCFSParentReturn.childReturn ((pair.1.1, pair.2), pair.1.2) =
        LCFSParentReturn.returnAfter pair.1.1 pair.1.2 (LCFSParentReturn.freshInput pair.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEligible] with pair hp
    exact LCFSParentReturn.childReturn_eq_returnAfter pair.1.1 pair.1.2 hp.1 hp.2.1 pair.2
  calc
    _ = (μ.prod (tailLaw (rate : ℝ))).map
        (fun pair => LCFSParentReturn.returnAfter pair.1.1 pair.1.2
          (LCFSParentReturn.freshInput pair.2)) := Measure.map_congr hEqual
    _ = (μ.prod (source (rate : ℝ) (Measure.dirac initial))).map
        (fun pair => LCFSParentReturn.returnAfter pair.1.1 pair.1.2 pair.2) := by
      rw [← hExpose.map_eq, Measure.map_map measurable_returnAfter hExpose.measurable]
      rfl
    _ = _ := returnAfter_law hr hRate μ hEligible

def preemptionSet : Set Run := {sample | (sample.1.1, sample.2) ∈ eligible}

theorem measurableSet_preemptionSet : MeasurableSet preemptionSet :=
  measurableSet_eligible.preimage (measurable_fst.fst.prodMk measurable_snd)

def preempt (law : Measure Run) : Measure Run :=
  (law.restrict preemptionSet).map LCFSParentReturn.childReturn

def posterior (rate : ℝ) (μ : Measure LCFSParserProcess.State) : Measure LCFSParserProcess.State :=
  ((((μ.prod (expMeasure rate)).restrict eligible).prod (LCFSParsedTree.law rate)).map resumed)

theorem posterior_sfinite {rate : ℝ≥0} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ] : SFinite (posterior (rate : ℝ) μ) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  unfold posterior
  infer_instance

/-- Exact parent macro-step factorization for random parent states.
The discarded mass is the completion branch, not a normalization. -/
theorem preempt_source {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure LCFSParserProcess.State) [SFinite μ] :
    preempt (source (rate : ℝ) μ) = source (rate : ℝ) (posterior (rate : ℝ) μ) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have hSet : MeasurableSet (eligible ×ˢ (Set.univ : Set Tail)) :=
    measurableSet_eligible.prod MeasurableSet.univ
  have hSwap := (swapLast_preserving μ (tailLaw (rate : ℝ)) (expMeasure (rate : ℝ))).restrict_preimage hSet
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hSwap
  have hm : Measurable (fun pair : (LCFSParserProcess.State × ℝ) × Tail =>
      LCFSParentReturn.childReturn ((pair.1.1, pair.2), pair.1.2)) :=
    LCFSParentReturn.measurable_childReturn.comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have hMap := congrArg (fun law => law.map
    (fun pair : (LCFSParserProcess.State × ℝ) × Tail =>
      LCFSParentReturn.childReturn ((pair.1.1, pair.2), pair.1.2))) hSwap.map_eq
  rw [Measure.map_map hm hSwap.measurable] at hMap
  have hPreimage : (swapLast : Run → (LCFSParserProcess.State × ℝ) × Tail) ⁻¹'
      (eligible ×ˢ (Set.univ : Set Tail)) = preemptionSet := by
    ext sample
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  rw [hPreimage] at hMap
  change preempt (source (rate : ℝ) μ) =
    (((μ.prod (expMeasure (rate : ℝ))).restrict eligible).prod (tailLaw (rate : ℝ))).map
      (fun pair => LCFSParentReturn.childReturn ((pair.1.1, pair.2), pair.1.2)) at hMap
  rw [hMap]
  exact actual_return_law hr hRate _ (ae_restrict_mem measurableSet_eligible)

def interruptionLaw (rate : ℝ) (μ : Measure LCFSParserProcess.State) : ℕ → Measure LCFSParserProcess.State
  | 0 => μ
  | n + 1 => posterior rate (interruptionLaw rate μ n)

theorem interruptionLaw_sfinite {rate : ℝ≥0} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ] (n : ℕ) :
    SFinite (interruptionLaw (rate : ℝ) μ n) := by
  induction n with
  | zero => exact inferInstanceAs (SFinite μ)
  | succ n ih =>
    have := ih
    exact posterior_sfinite hr _

def runInterruptions : ℕ → Measure Run → Measure Run
  | 0, law => law
  | n + 1, law => preempt (runInterruptions n law)

/-- After every finite number of genuine parent interruptions and complete
child busy periods, the unused input retains its independent source law.
All completed child trees and branch probabilities remain in the state law. -/
theorem finite_interruptions_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure LCFSParserProcess.State) [SFinite μ] (n : ℕ) :
    runInterruptions n (source (rate : ℝ) μ) =
      source (rate : ℝ) (interruptionLaw (rate : ℝ) μ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := interruptionLaw_sfinite hr μ n
    rw [runInterruptions, ih, preempt_source hr hRate]
    rfl

end ButterflyQueues.LCFSParentKernel
