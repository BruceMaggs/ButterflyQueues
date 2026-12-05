module
public import ButterflyQueues.LCFSParentCompletion
public import ButterflyQueues.LCFSPayloadServiceKernel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSOwnService
open LCFSTreeParser LCFSParserProcess

/-- The root's own service clock is separate from chronological time:
children advance chronological time while suspending the root's clock. -/
def encode (work time : ℝ) (children : Children) : LCFSParserProcess.State :=
  ([Real.toNNReal (1 - work)], time, [(0, work, children)], [])

theorem measurable_encode : Measurable (fun pair : (ℝ × ℝ) × Children =>
    encode pair.1.1 pair.1.2 pair.2) := by
  have hr : Measurable (fun pair : (ℝ × ℝ) × Children => [Real.toNNReal (1 - pair.1.1)]) :=
    FiniteListSpace.measurable_cons.comp
    (((measurable_real_toNNReal.comp (measurable_const.sub measurable_fst.fst))).prodMk measurable_const)
  have hp : Measurable (fun pair : (ℝ × ℝ) × Children => ((0 : unitInterval), pair.1.1, pair.2)) :=
    measurable_const.prodMk (measurable_fst.fst.prodMk measurable_snd)
  exact hr.prodMk (measurable_fst.snd.prodMk
    ((FiniteListSpace.measurable_cons.comp (hp.prodMk measurable_const)).prodMk measurable_const))

theorem encode_root (work time : ℝ) (children : Children) :
    encode work time children ∈ LCFSParentCompletion.rootStates := ⟨rfl, rfl⟩

theorem encode_initial : encode 0 0 [] = initial := by
  simp [encode, initial, projectHistory, LCFSTreeClock.ofHistory, LCFSEventIteration.Queue.initial,
    parse, consume, empty, LCFSTreeParser.arrive, fresh]

theorem threshold_encode (work time : ℝ) (children : Children) (hw : work ≤ 1) :
    threshold (encode work time children) = 1 - work := by
  change (Real.toNNReal (1 - work) : ℝ) = 1 - work
  exact Real.coe_toNNReal _ (by linarith)

theorem eligible_encode (work time gap : ℝ) (children : Children) (hw : work ≤ 1) :
    (encode work time children, gap) ∈ LCFSParentKernel.eligible ↔
      0 ≤ gap ∧ gap < 1 - work := by
  change (0 ≤ gap ∧ gap < threshold (encode work time children) ∧ [_] ≠ []) ↔ _
  rw [threshold_encode work time children hw]
  simp

theorem residual_sub (work gap : ℝ) (hg : 0 ≤ gap) (hBefore : gap ≤ 1 - work) :
    Real.toNNReal (1 - work) - Real.toNNReal gap = Real.toNNReal (1 - (work + gap)) := by
  have hw : 0 ≤ 1 - work := hg.trans hBefore
  have hLe : Real.toNNReal gap ≤ Real.toNNReal (1 - work) :=
    Real.toNNReal_mono hBefore
  apply NNReal.eq
  rw [NNReal.coe_sub hLe, Real.coe_toNNReal _ hw, Real.coe_toNNReal _ hg,
    Real.coe_toNNReal _ (by linarith)]
  ring

theorem resumed_encode (work time gap : ℝ) (children : Children) (tree : LCFSBusyTree.Tree)
    (hg : 0 ≤ gap) (hBefore : gap ≤ 1 - work) :
    LCFSParentKernel.resumed ((encode work time children, gap), tree) =
      encode (work + gap) (time + gap + (LCFSBusyTree.count tree : ℝ))
        ((clipMark (work + gap), tree) :: children) := by
  change ((Real.toNNReal (1 - work) - Real.toNNReal gap) :: [], _) = _
  rw [residual_sub work gap hg hBefore]
  rfl

theorem completion_tree (work time : ℝ) (children : Children) :
    LCFSParentCompletion.rootTree (complete (encode work time children)) = assemble children := rfl

theorem completion_time (work time : ℝ) (children : Children) (hw : work ≤ 1) :
    (complete (encode work time children)).2.1 = time + (1 - work) := by
  change time + threshold (encode work time children) = _
  rw [threshold_encode work time children hw]

theorem interruption_mark (work gap : ℝ) (hw : 0 ≤ work) (hg : 0 ≤ gap)
    (hBefore : gap ≤ 1 - work) : (clipMark (work + gap) : ℝ) = work + gap :=
  clipMark_eq _ ⟨by linarith, by linarith⟩

/-- Concrete parent preemption/child-return law in own-service coordinates.
The child payload is the actual source-driven parsed tree. -/
theorem returnAfter_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (work time gap : ℝ) (children : Children) (hw : work ≤ 1) (hg : 0 ≤ gap)
    (hBefore : gap < 1 - work) :
    (LCFSEventIteration.source (rate : ℝ) (Measure.dirac initial)).map
      (LCFSParentReturn.returnAfter (encode work time children) gap) =
      LCFSEventIteration.source (rate : ℝ) ((LCFSParsedTree.law (rate : ℝ)).map
        (fun tree => encode (work + gap) (time + gap + (LCFSBusyTree.count tree : ℝ))
          ((clipMark (work + gap), tree) :: children))) := by
  have hThreshold : gap < threshold (encode work time children) := by
    rw [threshold_encode work time children hw]
    exact hBefore
  have h := LCFSParentReturn.returnAfter_law hr hRate (encode work time children)
    (0, work, children) [] rfl gap hg hThreshold
  have hMap : (LCFSParsedTree.law (rate : ℝ)).map
      (LCFSParentReturn.resumed (encode work time children) (0, work, children) [] gap) =
      (LCFSParsedTree.law (rate : ℝ)).map
        (fun tree => encode (work + gap) (time + gap + (LCFSBusyTree.count tree : ℝ))
          ((clipMark (work + gap), tree) :: children)) := by
    apply Measure.map_congr
    exact Filter.Eventually.of_forall (fun tree => resumed_encode work time gap children tree hg hBefore.le)
  rw [hMap] at h
  exact h

/-- Marked first-event equality specialized to the actual concrete child
tree law. This does not assume the unfinished full parent pattern law. -/
theorem marked_source_cloud_agreement {rate : ℝ≥0} (hr : 0 < rate)
    (a : unitInterval) (ha : a < 1)
    (F : PoissonPayloadRemaining.Event LCFSBusyTree.Tree → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ gap, LCFSPayloadServiceKernel.sourceStep rate a (LCFSParsedTree.law (rate : ℝ)) F gap
      ∂expMeasure (rate : ℝ)) =
      ∫⁻ sample, F (PoissonPayloadRemaining.firstEvent sample)
        ∂PoissonPayloadRemaining.cloudLaw rate a (LCFSParsedTree.law (rate : ℝ)) := by
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  exact LCFSPayloadServiceKernel.source_cloud_agreement hr a ha _ F hF

end ButterflyQueues.LCFSOwnService
