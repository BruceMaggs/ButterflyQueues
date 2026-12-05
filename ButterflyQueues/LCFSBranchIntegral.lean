module
public import ButterflyQueues.LCFSAssemblyPermutation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSBranchIntegral
open LCFSParserProcess

def preemptionTest (f : LCFSParserProcess.State → ℝ≥0∞)
    (pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree) : ℝ≥0∞ :=
  (LCFSParentKernel.eligible ×ˢ Set.univ).indicator (fun pair => f (LCFSParentKernel.resumed pair)) pair

theorem measurable_preemptionTest {f : LCFSParserProcess.State → ℝ≥0∞} (hf : Measurable f) :
    Measurable (preemptionTest f) :=
  (hf.comp LCFSParentKernel.measurable_resumed).indicator
    (LCFSParentKernel.measurableSet_eligible.prod MeasurableSet.univ)

def continuation (rate : ℝ) (f : LCFSParserProcess.State → ℝ≥0∞)
    (state : LCFSParserProcess.State) : ℝ≥0∞ :=
  ∫⁻ gap, ∫⁻ child, preemptionTest f ((state, gap), child) ∂LCFSParsedTree.law rate ∂expMeasure rate

theorem measurable_continuation {rate : ℝ≥0} (hr : 0 < rate)
    {f : LCFSParserProcess.State → ℝ≥0∞} (hf : Measurable f) :
    Measurable (continuation (rate : ℝ) f) := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  exact ((measurable_preemptionTest hf).lintegral_prod_right').lintegral_prod_right'

theorem posterior_lintegral {rate : ℝ≥0} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (f : LCFSParserProcess.State → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ state, f state ∂LCFSParentKernel.posterior (rate : ℝ) μ) =
      ∫⁻ state, continuation (rate : ℝ) f state ∂μ := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  have hRaw : Measurable (fun pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree =>
      f (LCFSParentKernel.resumed pair)) := hf.comp LCFSParentKernel.measurable_resumed
  have hInner : Measurable (fun pair : LCFSParserProcess.State × ℝ =>
      ∫⁻ child, preemptionTest f (pair, child) ∂LCFSParsedTree.law (rate : ℝ)) :=
    (measurable_preemptionTest hf).lintegral_prod_right'
  unfold LCFSParentKernel.posterior
  rw [lintegral_map hf LCFSParentKernel.measurable_resumed, lintegral_prod _ hRaw.aemeasurable,
    ← lintegral_indicator LCFSParentKernel.measurableSet_eligible]
  have hIndicator (pair : LCFSParserProcess.State × ℝ) :
      LCFSParentKernel.eligible.indicator
        (fun pair => ∫⁻ child, f (LCFSParentKernel.resumed (pair, child)) ∂LCFSParsedTree.law (rate : ℝ)) pair =
      ∫⁻ child, preemptionTest f (pair, child) ∂LCFSParsedTree.law (rate : ℝ) := by
    by_cases hp : pair ∈ LCFSParentKernel.eligible
    · simp [preemptionTest, hp]
    · simp [preemptionTest, hp]
  simp_rw [hIndicator]
  rw [lintegral_prod _ hInner.aemeasurable]
  rfl

def value (rate : ℝ) (F : LCFSParserProcess.State → ℝ≥0∞) : ℕ → LCFSParserProcess.State → ℝ≥0∞
  | 0 => fun state => ExponentialRestart.weight rate threshold state * F (complete state)
  | n + 1 => continuation rate (value rate F n)

theorem measurable_value {rate : ℝ≥0} (hr : 0 < rate)
    {F : LCFSParserProcess.State → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    Measurable (value (rate : ℝ) F n) := by
  induction n with
  | zero =>
    exact (ExponentialRestart.measurable_weight _ measurable_threshold).mul
      (hF.comp measurable_complete)
  | succ n ih => exact measurable_continuation hr ih

theorem completion_lintegral (rate : ℝ) (μ : Measure LCFSParserProcess.State)
    (F : LCFSParserProcess.State → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ state, F state ∂LCFSParentCompletion.completionLaw rate μ) =
      ∫⁻ state, value rate F 0 state ∂μ := by
  rw [LCFSParentCompletion.completionLaw, lintegral_map hF measurable_complete]
  exact lintegral_withDensity_eq_lintegral_mul _
    (ExponentialRestart.measurable_weight _ measurable_threshold) (hF.comp measurable_complete)

/-- The recursively evaluated branch functional is the actual finite
parent-branch integral, including every exponential branch weight. -/
theorem branch_lintegral {rate : ℝ≥0} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (F : LCFSParserProcess.State → ℝ≥0∞) (hF : Measurable F) (n : ℕ) :
    (∫⁻ state, F state ∂LCFSParentCompletion.completionLaw (rate : ℝ)
      (LCFSParentKernel.interruptionLaw (rate : ℝ) μ n)) =
      ∫⁻ state, value (rate : ℝ) F n state ∂μ := by
  induction n generalizing μ with
  | zero => exact completion_lintegral _ μ F hF
  | succ n ih =>
    have := LCFSParentKernel.posterior_sfinite hr μ
    rw [← LCFSParentCompletion.interruptionLaw_succ_start, ih,
      posterior_lintegral hr μ _ (measurable_value hr hF n)]
    rfl

def traceTest (F : LCFSAssemblyPermutation.Trace → ℝ≥0∞)
    (state : LCFSParserProcess.State) : ℝ≥0∞ :=
  F (LCFSAssemblyPermutation.trace (LCFSParentCompletion.rootTree state))

theorem measurable_traceTest {F : LCFSAssemblyPermutation.Trace → ℝ≥0∞} (hF : Measurable F) :
    Measurable (traceTest F) :=
  hF.comp (LCFSAssemblyPermutation.measurable_trace.comp LCFSParentCompletion.measurable_rootTree)

theorem continuation_encode {rate : ℝ≥0} (hr : 0 < rate)
    (f : LCFSParserProcess.State → ℝ≥0∞) (a : unitInterval) (time : ℝ)
    (saved : LCFSTreeParser.Children) :
    continuation (rate : ℝ) f (LCFSOwnService.encode (a : ℝ) time saved) =
      ∫⁻ gap, ∫⁻ child, f (LCFSOwnService.encode (LCFSArrivalClock.mark a gap : ℝ)
        (time + gap + (LCFSBusyTree.count child : ℝ)) ((LCFSArrivalClock.mark a gap, child) :: saved))
          ∂LCFSParsedTree.law (rate : ℝ)
            ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ))) := by
  rw [continuation, ← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr_ae
  filter_upwards [QueueInput.expMeasure_ae_pos (show (0 : ℝ) < rate from hr)] with gap hg
  by_cases hBefore : gap < 1 - (a : ℝ)
  · have hEligible : (LCFSOwnService.encode (a : ℝ) time saved, gap) ∈ LCFSParentKernel.eligible :=
      (LCFSOwnService.eligible_encode _ _ _ _ a.property.2).mpr ⟨hg.le, hBefore⟩
    have hMark : (LCFSArrivalClock.mark a gap : ℝ) = (a : ℝ) + gap :=
      LCFSOwnService.interruption_mark (a : ℝ) gap a.property.1 hg.le hBefore.le
    rw [Set.indicator_of_mem hBefore]
    apply lintegral_congr
    intro child
    unfold preemptionTest
    rw [Set.indicator_of_mem (show ((LCFSOwnService.encode (a : ℝ) time saved, gap), child) ∈
      LCFSParentKernel.eligible ×ˢ Set.univ from ⟨hEligible, Set.mem_univ _⟩),
      LCFSOwnService.resumed_encode _ _ _ _ _ hg.le hBefore.le, hMark]
    rfl
  · have hNot : (LCFSOwnService.encode (a : ℝ) time saved, gap) ∉ LCFSParentKernel.eligible := by
      rw [LCFSOwnService.eligible_encode _ _ _ _ a.property.2]
      exact fun h => hBefore h.2
    rw [Set.indicator_of_notMem hBefore]
    have hZero (child : LCFSBusyTree.Tree) :
        preemptionTest f ((LCFSOwnService.encode (a : ℝ) time saved, gap), child) = 0 := by
      apply Set.indicator_of_notMem
      exact fun h => hNot h.1
    simp_rw [hZero]
    exact lintegral_zero

/-- Finite actual parent branches and marked Poisson patterns agree on
the complete count/arrival-departure-measure trace, for every child count. -/
theorem value_encode_eq_pattern {rate : ℝ≥0} (hr : 0 < rate)
    (F : LCFSAssemblyPermutation.Trace → ℝ≥0∞) (hF : Measurable F) (n : ℕ)
    (a : unitInterval) (ha : a < 1) (time : ℝ) (saved : LCFSTreeParser.Children) :
    value (rate : ℝ) (traceTest F) n (LCFSOwnService.encode (a : ℝ) time saved) =
      LCFSAssemblyPermutation.patternIntegral rate (LCFSParsedTree.law (rate : ℝ)) a saved n F := by
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  induction n generalizing a time saved with
  | zero =>
    rw [LCFSAssemblyPermutation.patternIntegral_zero rate _ a ha saved F hF]
    change ExponentialRestart.weight (rate : ℝ) threshold _ * traceTest F (complete _) = _
    rw [ExponentialRestart.weight, LCFSOwnService.threshold_encode _ _ _ a.property.2]
    rfl
  | succ n ih =>
    change continuation (rate : ℝ) (value (rate : ℝ) (traceTest F) n) _ = _
    rw [continuation_encode hr, LCFSAssemblyPermutation.patternIntegral_succ hr _ a ha saved n F hF]
    apply lintegral_congr_ae
    have hGap : ∀ᵐ gap ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ))),
        0 ≤ gap ∧ gap < 1 - (a : ℝ) := by
      filter_upwards [ae_restrict_of_ae (QueueInput.expMeasure_ae_pos (show (0 : ℝ) < rate from hr)),
        ae_restrict_mem measurableSet_Iio] with gap hg hb
      exact ⟨hg.le, hb⟩
    filter_upwards [hGap] with gap hg
    have hMark : (LCFSArrivalClock.mark a gap : ℝ) = (a : ℝ) + gap :=
      LCFSOwnService.interruption_mark (a : ℝ) gap a.property.1 hg.1 hg.2.le
    have hMarkLt : LCFSArrivalClock.mark a gap < 1 := by
      change (LCFSArrivalClock.mark a gap : ℝ) < 1
      rw [hMark]
      linarith [hg.2]
    apply lintegral_congr
    intro child
    exact ih _ hMarkLt _ _

theorem initial_branch_eq_pattern {rate : ℝ≥0} (hr : 0 < rate)
    (F : LCFSAssemblyPermutation.Trace → ℝ≥0∞) (hF : Measurable F) (n : ℕ) :
    (∫⁻ state, traceTest F state ∂LCFSParentCompletion.completionLaw (rate : ℝ)
      (LCFSParentKernel.interruptionLaw (rate : ℝ) (Measure.dirac initial) n)) =
      LCFSAssemblyPermutation.patternIntegral rate (LCFSParsedTree.law (rate : ℝ)) 0 [] n F := by
  rw [branch_lintegral hr _ _ (measurable_traceTest hF) n,
    lintegral_dirac' _ (measurable_value hr (measurable_traceTest hF) n)]
  rw [← LCFSOwnService.encode_initial]
  exact value_encode_eq_pattern hr F hF n 0 (by norm_num) 0 []

theorem countTest_tsum {E : Type*} (F : List E → ℝ≥0∞) (list : List E) :
    (∑' n : ℕ, PoissonPatternRemoval.countTest n F list) = F list := by
  classical
  rw [tsum_eq_single list.length]
  · simp [PoissonPatternRemoval.countTest]
  · intro n hn
    simp [PoissonPatternRemoval.countTest, Ne.symm hn]

theorem patternIntegral_tsum (rate : ℝ≥0) (ν : Measure LCFSBusyTree.Tree)
    (a : unitInterval) (saved : LCFSTreeParser.Children)
    (F : LCFSAssemblyPermutation.Trace → ℝ≥0∞) (hF : Measurable F) :
    (∑' n : ℕ, LCFSAssemblyPermutation.patternIntegral rate ν a saved n F) =
      ∫⁻ children, LCFSAssemblyPermutation.observable F saved children
        ∂PoissonPattern.law rate (PoissonPayloadRemaining.remaining a ν) := by
  unfold LCFSAssemblyPermutation.patternIntegral
  rw [← lintegral_tsum (fun n => (PoissonPatternRemoval.measurable_countTest n
    (LCFSAssemblyPermutation.measurable_observable hF saved)).aemeasurable)]
  exact lintegral_congr (fun children => countTest_tsum _ children)

theorem remaining_zero (ν : Measure LCFSBusyTree.Tree) :
    PoissonPayloadRemaining.remaining 0 ν = (volume : Measure unitInterval).prod ν := by
  have hMem : ∀ᵐ x : unitInterval ∂volume, x ∈ Set.Ioi (0 : unitInterval) := by
    rw [ae_iff]
    change (volume : Measure unitInterval) (Set.Ioi 0)ᶜ = 0
    rw [Set.compl_Ioi, unitInterval.volume_Iic]
    simp
  rw [PoissonPayloadRemaining.remaining, PoissonRemainingKernel.remaining,
    Measure.restrict_eq_self_of_ae_mem hMem]

/-- Full actual busy-period trace branching identity. No identification
of a synthetic tree law is assumed: every child payload has the actual
source-driven parsed-tree law. Arbitrary iid labels are harmless only
after passing to the complete count/arrival-departure-measure trace. -/
theorem trace_branching_integral {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (F : LCFSAssemblyPermutation.Trace → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ tree, F (LCFSAssemblyPermutation.trace tree) ∂LCFSParsedTree.law (rate : ℝ)) =
      ∫⁻ children, F (LCFSAssemblyPermutation.trace (LCFSTreeParser.assemble children))
        ∂PoissonPattern.law rate ((volume : Measure unitInterval).prod (LCFSParsedTree.law (rate : ℝ))) := by
  have hTrace : Measurable (fun tree => F (LCFSAssemblyPermutation.trace tree)) :=
    hF.comp LCFSAssemblyPermutation.measurable_trace
  conv_lhs =>
    rw [LCFSParentCompletion.parsedTree_branching_law hr hRate,
      lintegral_map hTrace LCFSParentCompletion.measurable_rootTree,
      LCFSParentCompletion.rootHistoryLaw, lintegral_sum_measure]
  change (∑' n : ℕ, ∫⁻ state, traceTest F state ∂LCFSParentCompletion.completionLaw (rate : ℝ)
    (LCFSParentKernel.interruptionLaw (rate : ℝ) (Measure.dirac initial) n)) = _
  simp_rw [initial_branch_eq_pattern hr F hF]
  rw [patternIntegral_tsum rate _ 0 [] F hF, remaining_zero]
  simp only [LCFSAssemblyPermutation.observable, List.append_nil]

/-- Measure form of the concrete marked-Poisson branching identity. -/
theorem trace_branching_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSParsedTree.law (rate : ℝ)).map LCFSAssemblyPermutation.trace =
      (PoissonPattern.law rate ((volume : Measure unitInterval).prod (LCFSParsedTree.law (rate : ℝ)))).map
        (fun children => LCFSAssemblyPermutation.trace (LCFSTreeParser.assemble children)) := by
  apply Measure.ext_of_lintegral _
  intro F hF
  have hAssembly : Measurable (fun children => LCFSAssemblyPermutation.trace (LCFSTreeParser.assemble children)) :=
    LCFSAssemblyPermutation.measurable_trace.comp LCFSTreeParser.measurable_assemble
  rw [lintegral_map hF LCFSAssemblyPermutation.measurable_trace, lintegral_map hF hAssembly]
  exact trace_branching_integral hr hRate F hF

end ButterflyQueues.LCFSBranchIntegral
