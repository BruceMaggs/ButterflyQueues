module
public import ButterflyQueues.LCFSConcreteCycles

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSBusyRegeneration
open LCFSEventIteration LCFSAssemblyPermutation LCFSTraceCovariance
open LCFSTermination (Raw)

abbrev Block := Trace × ℝ
def unitLaw (rate : ℝ) : Measure Raw := source rate (Measure.dirac Queue.initial)
def blockLaw (rate : ℝ) : Measure Block := (concreteLaw rate).prod (expMeasure rate)

def observeReturn (sample : Raw) : Sample Trace :=
  ((trace (LCFSParsedTree.root sample.1.1), sample.1.2), sample.2)

theorem measurable_observeReturn : Measurable observeReturn :=
  ((((measurable_trace.comp LCFSParsedTree.measurable_root).comp measurable_fst.fst).prodMk
    measurable_fst.snd).prodMk measurable_snd)

theorem return_joint_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSTermination.returnedLaw (rate : ℝ)).map observeReturn = source (rate : ℝ) (concreteLaw (rate : ℝ)) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  have hp : MeasurePreserving trace (LCFSParsedTree.law (rate : ℝ)) (concreteLaw (rate : ℝ)) :=
    ⟨measurable_trace, rfl⟩
  have hProduct : MeasurePreserving (fun sample : Sample LCFSBusyTree.Tree =>
      ((trace sample.1.1, sample.1.2), sample.2)) (source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)))
        (source (rate : ℝ) (concreteLaw (rate : ℝ))) :=
    (hp.prod (MeasurePreserving.id (tailLaw (rate : ℝ)))).prod
      (MeasurePreserving.id (expMeasure (rate : ℝ)))
  have hTree : (LCFSTermination.returnedLaw (rate : ℝ)).map LCFSChildReturnLaw.observeChild =
      source (rate : ℝ) (LCFSParsedTree.law (rate : ℝ)) :=
    LCFSParsedTree.restart_joint_law (show (0 : ℝ) < rate from hr) hRate
  have hMarked : Measurable (fun sample : Sample LCFSBusyTree.Tree =>
      ((trace sample.1.1, sample.1.2), sample.2)) := hProduct.measurable
  rw [← hProduct.map_eq, ← hTree, Measure.map_map hMarked LCFSChildReturnLaw.measurable_observeChild]
  rfl

def unitFromTail (tail : Tail) : Raw := ((Queue.initial, fun k => tail (k + 1)), tail 0)

theorem unitFromTail_preserving {rate : ℝ} (hr : 0 < rate) :
    MeasurePreserving unitFromTail (tailLaw rate) (unitLaw rate) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hInsert : MeasurePreserving (Prod.mk Queue.initial) (tailLaw rate)
      ((Measure.dirac Queue.initial).prod (tailLaw rate)) :=
    ⟨measurable_prodMk_left, by rw [Measure.dirac_prod]⟩
  have hTailHead := (Measure.measurePreserving_swap
    (μ := expMeasure rate) (ν := tailLaw rate)).comp (LCFSClockRestart.head_tail_preserving (expMeasure rate))
  exact (hInsert.prod (MeasurePreserving.id (expMeasure rate))).comp hTailHead

/-- Extract a concrete busy trace and its following idle gap, then start
the next unit root from the untouched source tail. -/
def peel (sample : Raw) : Block × Raw :=
  let result := LCFSTermination.returned sample
  ((trace (LCFSParsedTree.root result.1.1), result.2), unitFromTail result.1.2)

theorem peel_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving peel (unitLaw (rate : ℝ)) ((blockLaw (rate : ℝ)).prod (unitLaw (rate : ℝ))) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have := concreteLaw_probability hr
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  have : IsProbabilityMeasure (unitLaw (rate : ℝ)) := by unfold unitLaw source; infer_instance
  have hReturn : MeasurePreserving LCFSTermination.returned (unitLaw (rate : ℝ))
      (LCFSTermination.returnedLaw (rate : ℝ)) := ⟨LCFSTermination.measurable_returned, rfl⟩
  have hObs : MeasurePreserving observeReturn (LCFSTermination.returnedLaw (rate : ℝ))
      (source (rate : ℝ) (concreteLaw (rate : ℝ))) := ⟨measurable_observeReturn, return_joint_law hr hRate⟩
  have hSwap := swapLast_preserving (concreteLaw (rate : ℝ)) (tailLaw (rate : ℝ)) (expMeasure (rate : ℝ))
  have hFresh := (MeasurePreserving.id (blockLaw (rate : ℝ))).prod
    (unitFromTail_preserving (show (0 : ℝ) < rate from hr))
  exact hFresh.comp (hSwap.comp (hObs.comp hReturn))

def listLaw (rate : ℝ) : ℕ → Measure (List Block)
  | 0 => Measure.dirac []
  | n + 1 => ((blockLaw rate).prod (listLaw rate n)).map (fun pair => pair.1 :: pair.2)

theorem listLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (n : ℕ) :
    IsProbabilityMeasure (listLaw (rate : ℝ) n) := by
  have := concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ([] : List Block)))
  | succ n ih =>
    have := ih
    unfold listLaw
    infer_instance

/-- Extract a finite sequence of concrete busy+idle blocks, retaining the
entire unused unit-root source as the second component. -/
def cyclePrefix : ℕ → Raw → List Block × Raw
  | 0, sample => ([], sample)
  | n + 1, sample =>
      let first := peel sample
      let rest := cyclePrefix n first.2
      (first.1 :: rest.1, rest.2)

theorem prefix_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (n : ℕ) :
    MeasurePreserving (cyclePrefix n) (unitLaw (rate : ℝ))
      ((listLaw (rate : ℝ) n).prod (unitLaw (rate : ℝ))) := by
  have := concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  have : IsProbabilityMeasure (unitLaw (rate : ℝ)) := by unfold unitLaw source; infer_instance
  induction n with
  | zero => exact ⟨measurable_const.prodMk measurable_id, (Measure.dirac_prod _).symm⟩
  | succ n ih =>
    have := listLaw_probability hr n
    have hRest := (MeasurePreserving.id (blockLaw (rate : ℝ))).prod ih
    have hAssoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc (blockLaw (rate : ℝ)) (listLaw (rate : ℝ) n) (unitLaw (rate : ℝ)))
    have hCons : MeasurePreserving (fun pair : Block × List Block => pair.1 :: pair.2)
        ((blockLaw (rate : ℝ)).prod (listLaw (rate : ℝ) n)) (listLaw (rate : ℝ) (n + 1)) :=
      ⟨FiniteListSpace.measurable_cons, rfl⟩
    exact (hCons.prod (MeasurePreserving.id (unitLaw (rate : ℝ)))).comp
      (hAssoc.comp (hRest.comp (peel_preserving hr hRate)))

/-- The recursive block law is precisely the finite prefix of iid concrete cycles. -/
theorem iid_prefix_preserving {rate : ℝ≥0} (hr : 0 < rate) (n : ℕ) :
    MeasurePreserving (PoissonPattern.takeMarks n)
      (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))) (listLaw (rate : ℝ) n) := by
  have := concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  induction n with
  | zero =>
    refine ⟨PoissonPattern.measurable_prefix 0, ?_⟩
    change Measure.map (fun _ : ℕ → Block => ([] : List Block)) _ = Measure.dirac []
    simp
  | succ n ih =>
    have hTail := (MeasurePreserving.id (blockLaw (rate : ℝ))).prod ih
    have hCons : MeasurePreserving (fun pair : Block × List Block => pair.1 :: pair.2)
        ((blockLaw (rate : ℝ)).prod (listLaw (rate : ℝ) n)) (listLaw (rate : ℝ) (n + 1)) :=
      ⟨FiniteListSpace.measurable_cons, rfl⟩
    convert hCons.comp (hTail.comp (LCFSClockRestart.head_tail_preserving (blockLaw (rate : ℝ)))) using 1
    funext sample
    simp [Function.comp_def, PoissonPattern.takeMarks, PoissonPattern.vectorList, List.ofFn_succ]

theorem listLaw_eq_fixedLaw {rate : ℝ≥0} (hr : 0 < rate) (n : ℕ) :
    listLaw (rate : ℝ) n = PoissonPattern.fixedLaw (blockLaw (rate : ℝ)) n := by
  have := concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  rw [← (iid_prefix_preserving hr n).map_eq, PoissonPattern.prefix_law]

/-- Actual successive busy traces and idle gaps have the iid block law;
the complete unused source remains independent of all of them. -/
theorem concrete_prefix_joint_law {rate : ℝ≥0} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (n : ℕ) :
    (unitLaw (rate : ℝ)).map (cyclePrefix n) =
      (PoissonPattern.fixedLaw (blockLaw (rate : ℝ)) n).prod (unitLaw (rate : ℝ)) := by
  rw [(prefix_preserving hr hRate n).map_eq, listLaw_eq_fixedLaw hr]
end ButterflyQueues.LCFSBusyRegeneration
