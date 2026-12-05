module
public import ButterflyQueues.LCFSParentStopped

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParentCompletion
open LCFSEventIteration LCFSParserProcess

/-- One active root parent, including its already completed child trees. -/
def rootStates : Set LCFSParserProcess.State :=
  {state | state.1.length = 1 ∧ state.2.2.1.length = 1}

theorem measurableSet_rootStates : MeasurableSet rootStates :=
  (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_fst)
    measurable_const).inter
  (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_snd.snd.fst)
    measurable_const)

theorem initial_root : initial ∈ rootStates := ⟨rfl, rfl⟩

theorem root_not_terminal {state : LCFSParserProcess.State} (h : state ∈ rootStates) :
    state ∉ LCFSParserProcess.terminal := by
  change ¬ state.1.length = 0
  rw [h.1]
  omega

theorem root_frames_nonempty {state : LCFSParserProcess.State} (h : state ∈ rootStates) :
    state.2.2.1 ≠ [] := by
  intro he
  have hf := h.2
  rw [he] at hf
  simp at hf

theorem resumed_root (pair : (LCFSParserProcess.State × ℝ) × LCFSBusyTree.Tree)
    (h : pair.1.1 ∈ rootStates) : LCFSParentKernel.resumed pair ∈ rootStates := by
  constructor
  · change ((pair.1.1.1[0]?.getD 0 - Real.toNNReal pair.1.2) :: pair.1.1.1.drop 1).length = 1
    simp only [List.length_cons, List.length_drop, h.1, Nat.sub_self, zero_add]
  · change (_ :: pair.1.1.2.2.1.drop 1).length = 1
    simp only [List.length_cons, List.length_drop, h.2, Nat.sub_self, zero_add]

theorem posterior_root {rate : ℝ≥0} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    ∀ᵐ state ∂LCFSParentKernel.posterior (rate : ℝ) μ, state ∈ rootStates := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  unfold LCFSParentKernel.posterior
  apply (ae_map_iff LCFSParentKernel.measurable_resumed.aemeasurable
    (show MeasurableSet {state : LCFSParserProcess.State | state ∈ rootStates} from
      measurableSet_rootStates)).2
  have hBase : ∀ᵐ pair ∂(μ.prod (expMeasure (rate : ℝ))).restrict LCFSParentKernel.eligible,
      pair.1 ∈ rootStates := ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hRoot)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBase] with pair hp
  exact resumed_root pair hp

theorem source_root {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    ∀ᵐ sample ∂source rate μ, sample.1.1 ∈ rootStates := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hRoot)

theorem source_gap_nonneg {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ] :
    ∀ᵐ sample ∂source rate μ, 0 ≤ sample.2 := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  exact Measure.quasiMeasurePreserving_snd.ae ((QueueInput.expMeasure_ae_pos hr).mono
    (fun _ h => le_of_lt h))

def finish (law : Measure Run) : Measure Run :=
  (law.restrict LCFSParentKernel.preemptionSetᶜ).map next

def completionLaw (rate : ℝ) (μ : Measure LCFSParserProcess.State) : Measure LCFSParserProcess.State :=
  (μ.withDensity (ExponentialRestart.weight rate threshold)).map complete

theorem completionLaw_sfinite {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ] : SFinite (completionLaw rate μ) := by
  have h := LCFSEventIteration.posterior_sfinite μ hr threshold complete arrive false
  exact h

theorem completion_terminal (state : LCFSParserProcess.State) (h : state ∈ rootStates) :
    complete state ∈ LCFSParserProcess.terminal := by
  change (state.1.drop 1).length = 0
  simp only [List.length_drop, h.1, Nat.sub_self]

/-- The nonpreemption branch is exactly exponential survival followed by
completion; its remaining gap has the original independent law. -/
theorem finish_source {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    finish (source rate μ) = source rate (completionLaw rate μ) := by
  have hSet : LCFSParentKernel.preemptionSetᶜ =ᵐ[source rate μ]
      eventSet threshold false := by
    filter_upwards [source_root hr μ hRoot, source_gap_nonneg hr μ] with sample hs hg
    have hFrames := root_frames_nonempty hs
    have hEligible : sample ∈ LCFSParentKernel.preemptionSet ↔ sample.2 < threshold sample.1.1 :=
      ⟨fun h => h.2.1, fun h => ⟨hg, h, hFrames⟩⟩
    change (sample ∉ LCFSParentKernel.preemptionSet) ↔ threshold sample.1.1 ≤ sample.2
    rw [hEligible]
    exact not_lt
  unfold finish
  rw [Measure.restrict_congr_set hSet]
  have hNext : ∀ᵐ sample ∂(source rate μ).restrict (eventSet threshold false),
      next sample = eventMap threshold complete arrive false sample := by
    filter_upwards [ae_restrict_of_ae (source_root hr μ hRoot),
      ae_restrict_mem (show MeasurableSet (eventSet threshold false) from
        measurableSet_le (measurable_threshold.comp measurable_fst.fst) measurable_snd)] with sample hs hb
    have hLive := root_not_terminal hs
    have hBefore : ¬ sample.2 < threshold sample.1.1 := not_lt.mpr hb
    simp only [next, ite_eq_right hLive, ite_eq_right hBefore]
  calc
    _ = stepLaw threshold complete arrive false (source rate μ) := Measure.map_congr hNext
    _ = _ := step_factorization μ hr threshold measurable_threshold threshold_nonneg
      complete measurable_complete arrive measurable_arrive false

theorem source_live {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    ∀ᵐ sample ∂source rate μ, sample ∉ LCFSParentStopped.terminal :=
  (source_root hr μ hRoot).mono (fun _ h => root_not_terminal h)

theorem source_restrict_terminal {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    (source rate μ).restrict LCFSParentStopped.terminal = 0 :=
  Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr (source_live hr μ hRoot))

theorem completionLaw_terminal {rate : ℝ}
    (μ : Measure LCFSParserProcess.State)
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    ∀ᵐ state ∂completionLaw rate μ, state ∈ LCFSParserProcess.terminal := by
  unfold completionLaw
  apply (ae_map_iff measurable_complete.aemeasurable
    (show MeasurableSet {state : LCFSParserProcess.State | state ∈ LCFSParserProcess.terminal} from
      measurableSet_terminal)).2
  have hWeighted : ∀ᵐ state ∂μ.withDensity (ExponentialRestart.weight rate threshold),
      state ∈ rootStates := (withDensity_absolutelyContinuous μ _).ae_le hRoot
  exact hWeighted.mono (fun state h => completion_terminal state h)

theorem completed_source_terminal {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    ∀ᵐ sample ∂source rate (completionLaw rate μ), sample ∈ LCFSParentStopped.terminal := by
  have := completionLaw_sfinite hr μ
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (completionLaw_terminal μ hRoot))

theorem choice_true_set : {sample : Run | LCFSParentStopped.choice sample = true} =
    LCFSParentKernel.preemptionSet := by
  classical
  ext sample
  simp [LCFSParentStopped.choice]

theorem choice_false_set : {sample : Run | LCFSParentStopped.choice sample = false} =
    LCFSParentKernel.preemptionSetᶜ := by
  classical
  ext sample
  simp [LCFSParentStopped.choice]

theorem branch_true {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) (rest : List Bool) :
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move (true :: rest) (source (rate : ℝ) μ) =
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move rest (source (rate : ℝ) (LCFSParentKernel.posterior (rate : ℝ) μ)) := by
  have hRestr : (source (rate : ℝ) μ).restrict LCFSParentStopped.terminalᶜ = source (rate : ℝ) μ :=
    Measure.restrict_eq_self_of_ae_mem (source_live (show (0 : ℝ) < rate from hr) μ hRoot)
  rw [BinaryStoppedProcess.branch, hRestr, choice_true_set]
  change BinaryStoppedProcess.branch _ _ _ rest (LCFSParentKernel.preempt (source (rate : ℝ) μ)) = _
  rw [LCFSParentKernel.preempt_source hr hRate]

theorem branch_false {rate : ℝ} (hr : 0 < rate)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) (rest : List Bool) :
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move (false :: rest) (source rate μ) =
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move rest (source rate (completionLaw rate μ)) := by
  have hRestr : (source rate μ).restrict LCFSParentStopped.terminalᶜ = source rate μ :=
    Measure.restrict_eq_self_of_ae_mem (source_live hr μ hRoot)
  rw [BinaryStoppedProcess.branch, hRestr, choice_false_set]
  change BinaryStoppedProcess.branch _ _ _ rest (finish (source rate μ)) = _
  rw [finish_source hr μ hRoot]

def word (n : ℕ) : List Bool := List.replicate n true ++ [false]

theorem interruptionLaw_succ_start (rate : ℝ) (μ : Measure LCFSParserProcess.State) (n : ℕ) :
    LCFSParentKernel.interruptionLaw rate (LCFSParentKernel.posterior rate μ) n =
      LCFSParentKernel.interruptionLaw rate μ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (LCFSParentKernel.posterior rate) ih

/-- Exactly n complete child busy periods, followed by the root's own
completion, with the independent unused source stream retained. -/
theorem branch_word {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) (n : ℕ) :
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move (word n) (source (rate : ℝ) μ) =
    source (rate : ℝ) (completionLaw (rate : ℝ) (LCFSParentKernel.interruptionLaw (rate : ℝ) μ n)) := by
  induction n generalizing μ with
  | zero =>
    change BinaryStoppedProcess.branch _ _ _ [false] _ = _
    rw [branch_false (show (0 : ℝ) < rate from hr) μ hRoot []]
    exact Measure.restrict_eq_self_of_ae_mem
      (completed_source_terminal (show (0 : ℝ) < rate from hr) μ hRoot)
  | succ n ih =>
    change BinaryStoppedProcess.branch _ _ _ (true :: word n) _ = _
    rw [branch_true hr hRate μ hRoot (word n)]
    have := LCFSParentKernel.posterior_sfinite hr μ
    rw [ih _ (posterior_root hr μ hRoot)]
    rw [interruptionLaw_succ_start]

theorem branch_zero (events : List Bool) :
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move events 0 = 0 := by
  induction events with
  | nil => exact Measure.restrict_zero _
  | cons b rest ih =>
    simpa only [BinaryStoppedProcess.branch, Measure.restrict_zero, Measure.map_zero] using ih

theorem branch_after_terminal (law : Measure Run)
    (ht : ∀ᵐ sample ∂law, sample ∈ LCFSParentStopped.terminal)
    (b : Bool) (rest : List Bool) :
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move (b :: rest) law = 0 := by
  have hZero : law.restrict LCFSParentStopped.terminalᶜ = 0 :=
    Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr (ht.mono (fun _ h => not_not.mpr h)))
  rw [BinaryStoppedProcess.branch, hZero, Measure.restrict_zero, Measure.map_zero, branch_zero]

theorem branch_not_word {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (events : List Bool) (hNot : events ∉ Set.range word)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    BinaryStoppedProcess.branch LCFSParentStopped.terminal LCFSParentStopped.choice
      LCFSParentStopped.move events (source (rate : ℝ) μ) = 0 := by
  induction events generalizing μ with
  | nil => exact source_restrict_terminal (show (0 : ℝ) < rate from hr) μ hRoot
  | cons b rest ih =>
    cases b with
    | true =>
      rw [branch_true hr hRate μ hRoot rest]
      have := LCFSParentKernel.posterior_sfinite hr μ
      apply ih _ _ (posterior_root hr μ hRoot)
      rintro ⟨n, hn⟩
      apply hNot
      refine ⟨n + 1, ?_⟩
      change true :: word n = true :: rest
      rw [hn]
    | false =>
      cases rest with
      | nil => exact (hNot ⟨0, rfl⟩).elim
      | cons c tail =>
        rw [branch_false (show (0 : ℝ) < rate from hr) μ hRoot (c :: tail)]
        exact branch_after_terminal _
          (completed_source_terminal (show (0 : ℝ) < rate from hr) μ hRoot) c tail

theorem word_injective : Function.Injective word := by
  intro m n h
  have hLength := congrArg List.length h
  simpa only [word, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, Nat.add_right_cancel_iff] using hLength

theorem sum_branches_eq_sum_words {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (μ : Measure LCFSParserProcess.State) [SFinite μ]
    (hRoot : ∀ᵐ state ∂μ, state ∈ rootStates) :
    Measure.sum (fun events : List Bool => BinaryStoppedProcess.branch LCFSParentStopped.terminal
      LCFSParentStopped.choice LCFSParentStopped.move events (source (rate : ℝ) μ)) =
    Measure.sum (fun n : ℕ => BinaryStoppedProcess.branch LCFSParentStopped.terminal
      LCFSParentStopped.choice LCFSParentStopped.move (word n) (source (rate : ℝ) μ)) := by
  classical
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let f := fun events : List Bool => (BinaryStoppedProcess.branch LCFSParentStopped.terminal
    LCFSParentStopped.choice LCFSParentStopped.move events (source (rate : ℝ) μ)) s
  have hOff (events : List Bool) (he : events ∉ Set.range word) : f events = 0 := by
    change (BinaryStoppedProcess.branch _ _ _ events (source (rate : ℝ) μ)) s = 0
    rw [branch_not_word hr hRate events he μ hRoot]
    rfl
  have hSub : (∑' events : Set.range word, f events) = ∑' events, f events := by
    rw [tsum_subtype]
    apply tsum_congr
    intro events
    by_cases he : events ∈ Set.range word
    · exact Set.indicator_of_mem he f
    · rw [Set.indicator_of_notMem he f, hOff events he]
  exact ((Equiv.ofInjective word word_injective).tsum_eq (fun events : Set.range word => f events)).trans hSub |>.symm

def rootHistoryLaw (rate : ℝ) : Measure LCFSParserProcess.State :=
  Measure.sum (fun n : ℕ => completionLaw rate (LCFSParentKernel.interruptionLaw rate (Measure.dirac initial) n))

/-- Complete actual parent busy-period decomposition: sum over every
possible finite number of genuine interruptions, then complete the root.
All branch weights and the independent unused input are retained. -/
theorem returned_joint_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    LCFSParserProcess.returnedLaw (rate : ℝ) = source (rate : ℝ) (rootHistoryLaw (rate : ℝ)) := by
  have hRoot : ∀ᵐ state ∂Measure.dirac initial, state ∈ rootStates :=
    (ae_dirac_iff measurableSet_rootStates).mpr initial_root
  rw [← LCFSParentStopped.sum_branches_eq_returnedLaw hr hRate,
    sum_branches_eq_sum_words hr hRate _ hRoot]
  simp_rw [branch_word hr hRate _ hRoot]
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have hEach (n : ℕ) : SFinite (completionLaw (rate : ℝ)
      (LCFSParentKernel.interruptionLaw (rate : ℝ) (Measure.dirac initial) n)) := by
    have := LCFSParentKernel.interruptionLaw_sfinite hr (Measure.dirac initial) n
    exact completionLaw_sfinite (show (0 : ℝ) < rate from hr) _
  unfold source rootHistoryLaw
  rw [Measure.prod_sum_left, Measure.prod_sum_left]

theorem rootHistoryLaw_sfinite {rate : ℝ≥0} (hr : 0 < rate) :
    SFinite (rootHistoryLaw (rate : ℝ)) := by
  have hEach (n : ℕ) : SFinite (completionLaw (rate : ℝ)
      (LCFSParentKernel.interruptionLaw (rate : ℝ) (Measure.dirac initial) n)) := by
    have := LCFSParentKernel.interruptionLaw_sfinite hr (Measure.dirac initial) n
    exact completionLaw_sfinite (show (0 : ℝ) < rate from hr) _
  unfold rootHistoryLaw
  infer_instance

theorem returned_state_marginal {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSParserProcess.returnedLaw (rate : ℝ)).map (fun sample : Run => sample.1.1) =
      rootHistoryLaw (rate : ℝ) := by
  have := rootHistoryLaw_sfinite hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  rw [returned_joint_law hr hRate]
  exact ((measurePreserving_fst (μ := rootHistoryLaw (rate : ℝ)) (ν := tailLaw (rate : ℝ))).comp
    (measurePreserving_fst (μ := (rootHistoryLaw (rate : ℝ)).prod (tailLaw (rate : ℝ)))
      (ν := expMeasure (rate : ℝ)))).map_eq

theorem rootHistoryLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (rootHistoryLaw (rate : ℝ)) := by
  have := LCFSTermination.returnedLaw_probability (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (LCFSParserProcess.returnedLaw (rate : ℝ)) := by
    rw [← projected_return_law hr hRate]
    infer_instance
  rw [← returned_state_marginal hr hRate]
  infer_instance

def rootTree (state : LCFSParserProcess.State) : LCFSBusyTree.Tree :=
  state.2.2.2[0]?.getD LCFSDecode.leaf

theorem measurable_rootTree : Measurable rootTree :=
  (FiniteListSpace.measurable_getD 0).comp measurable_snd.snd.snd

/-- Concrete branching identity for the parsed tree: all parent
interruptions use independent actual child-tree laws, with the genuine
exponential arrival/completion weights and without a law-identification
hypothesis. Identifying this expansion with a Poisson marked pattern is
a further distributional step. -/
theorem parsedTree_branching_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    LCFSParsedTree.law (rate : ℝ) = (rootHistoryLaw (rate : ℝ)).map rootTree := by
  have hTree : Measurable (fun sample : Run => rootTree sample.1.1) :=
    measurable_rootTree.comp measurable_fst.fst
  rw [← returned_state_marginal hr hRate, Measure.map_map measurable_rootTree measurable_fst.fst,
    ← projected_return_law hr hRate]
  change LCFSParsedTree.law (rate : ℝ) =
    ((LCFSTermination.returnedLaw (rate : ℝ)).map project).map
      (fun sample : Run => rootTree sample.1.1)
  rw [Measure.map_map hTree measurable_project]
  rfl

end ButterflyQueues.LCFSParentCompletion
