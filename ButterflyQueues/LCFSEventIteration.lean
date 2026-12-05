module
public import ButterflyQueues.LCFSClockRestart

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace ButterflyQueues.LCFSEventIteration

def swapLast {A B C : Type*} (pair : (A × B) × C) : (A × C) × B :=
  ((pair.1.1, pair.2), pair.1.2)

theorem swapLast_preserving {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (π : Measure C) [SFinite μ] [SFinite ν] [SFinite π] :
    MeasurePreserving swapLast ((μ.prod ν).prod π) ((μ.prod π).prod ν) := by
  have hOne := measurePreserving_prodAssoc μ ν π
  have hTwo := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := π))
  have hThree := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ π ν)
  convert hThree.comp (hTwo.comp hOne) using 1
  funext pair
  rfl

abbrev Tail := ℕ → ℝ
abbrev Sample (H : Type*) := (H × Tail) × ℝ

def tailLaw (rate : ℝ) : Measure Tail := Measure.infinitePi (fun _ : ℕ => expMeasure rate)
def source {H : Type*} [MeasurableSpace H] (rate : ℝ) (μ : Measure H) : Measure (Sample H) :=
  (μ.prod (tailLaw rate)).prod (expMeasure rate)

variable {H : Type*} [MeasurableSpace H]

def arrivalSet (threshold : H → ℝ) : Set (H × ℝ) := {pair | pair.2 < threshold pair.1}

def eventSet (threshold : H → ℝ) (arrival : Bool) : Set (Sample H) :=
  if arrival then swapLast ⁻¹' (arrivalSet threshold ×ˢ Set.univ)
  else ExponentialRestart.survive (threshold ∘ Prod.fst)

def completeStep (threshold : H → ℝ) (complete : H → H) (pair : Sample H) : Sample H :=
  ((complete pair.1.1, pair.1.2), pair.2 - threshold pair.1.1)

def arrivalStep (arrive : H × ℝ → H) (pair : (H × ℝ) × Tail) : Sample H :=
  ((arrive pair.1, fun k => pair.2 (k + 1)), pair.2 0)

def eventMap (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H) (arrival : Bool) :
    Sample H → Sample H :=
  if arrival then arrivalStep arrive ∘ swapLast else completeStep threshold complete

def posterior (rate : ℝ) (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H)
    (arrival : Bool) (μ : Measure H) : Measure H :=
  if arrival then ((μ.prod (expMeasure rate)).restrict (arrivalSet threshold)).map arrive
  else (μ.withDensity (ExponentialRestart.weight rate threshold)).map complete

def stepLaw (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H)
    (arrival : Bool) (law : Measure (Sample H)) : Measure (Sample H) :=
  (law.restrict (eventSet threshold arrival)).map (eventMap threshold complete arrive arrival)

theorem arrivalStep_preserving (μ : Measure (H × ℝ)) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (arrive : H × ℝ → H) (ha : Measurable arrive) :
    MeasurePreserving (arrivalStep arrive) (μ.prod (tailLaw rate)) (source rate (μ.map arrive)) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hHeadTail := LCFSClockRestart.head_tail_preserving (expMeasure rate)
  have hTailHead := (Measure.measurePreserving_swap (μ := expMeasure rate) (ν := tailLaw rate)).comp hHeadTail
  have hUpdate : MeasurePreserving arrive μ (μ.map arrive) := ⟨ha, rfl⟩
  have hPair := hUpdate.prod hTailHead
  have hAssoc := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (μ.map arrive) (tailLaw rate) (expMeasure rate))
  convert hAssoc.comp hPair using 1
  · funext pair
    rfl
  · rfl
  · rfl

/-- Exact one-event subprobability law. Retaining the branch probability
is essential when later summing over possible finite event histories. -/
theorem step_factorization (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (hc : Measurable threshold) (hn : ∀ h, 0 ≤ threshold h)
    (complete : H → H) (hd : Measurable complete) (arrive : H × ℝ → H) (ha : Measurable arrive)
    (arrival : Bool) :
    stepLaw threshold complete arrive arrival (source rate μ) =
      source rate (posterior rate threshold complete arrive arrival μ) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  cases arrival with
  | false =>
    exact ExponentialRestart.update_with_tail μ (tailLaw rate) hr threshold hc hn complete hd
  | true =>
    have hSet : MeasurableSet (arrivalSet threshold ×ˢ (Set.univ : Set Tail)) :=
      (measurableSet_lt measurable_snd (hc.comp measurable_fst)).prod MeasurableSet.univ
    have hSwap := (swapLast_preserving μ (tailLaw rate) (expMeasure rate)).restrict_preimage hSet
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hSwap
    have hAfter := (arrivalStep_preserving ((μ.prod (expMeasure rate)).restrict (arrivalSet threshold))
      hr arrive ha).comp hSwap
    exact hAfter.map_eq

theorem posterior_sfinite (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H) (arrival : Bool) :
    SFinite (posterior rate threshold complete arrive arrival μ) := by
  have := isProbabilityMeasure_expMeasure hr
  cases arrival <;> unfold posterior <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

def runEvents (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H) :
    List Bool → Measure (Sample H) → Measure (Sample H)
  | [], law => law
  | arrival :: rest, law => runEvents threshold complete arrive rest (stepLaw threshold complete arrive arrival law)

def historyLaw (rate : ℝ) (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H) :
    List Bool → Measure H → Measure H
  | [], μ => μ
  | arrival :: rest, μ => historyLaw rate threshold complete arrive rest
      (posterior rate threshold complete arrive arrival μ)

theorem historyLaw_sfinite (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H) (events : List Bool) :
    SFinite (historyLaw rate threshold complete arrive events μ) := by
  induction events generalizing μ with
  | nil => change SFinite μ; infer_instance
  | cons arrival rest ih =>
    have := posterior_sfinite μ hr threshold complete arrive arrival
    exact ih _

/-- Joint law after any prescribed finite sequence of arrivals and service
completions. The history type may retain every event and observation.
Branch probabilities are retained, and the entire unused source is still
an independent iid tail and a fresh exponential residual clock. -/
theorem finite_history_joint_law (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (hc : Measurable threshold) (hn : ∀ h, 0 ≤ threshold h)
    (complete : H → H) (hd : Measurable complete) (arrive : H × ℝ → H) (ha : Measurable arrive)
    (events : List Bool) :
    runEvents threshold complete arrive events (source rate μ) =
      source rate (historyLaw rate threshold complete arrive events μ) := by
  induction events generalizing μ with
  | nil => rfl
  | cons arrival rest ih =>
    have := posterior_sfinite μ hr threshold complete arrive arrival
    rw [runEvents, step_factorization μ hr threshold hc hn complete hd arrive ha arrival]
    exact ih _

theorem normalize_source (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate) :
    ProbabilityTheory.cond (source rate μ) Set.univ =
      source rate (ProbabilityTheory.cond μ Set.univ) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hTail : ProbabilityTheory.cond (μ.prod (tailLaw rate)) Set.univ =
      (ProbabilityTheory.cond μ Set.univ).prod (tailLaw rate) := by
    simpa only [Set.univ_prod_univ] using LCFSClockRestart.cond_prod_left μ (tailLaw rate) Set.univ
  have hClock : ProbabilityTheory.cond ((μ.prod (tailLaw rate)).prod (expMeasure rate)) Set.univ =
      (ProbabilityTheory.cond (μ.prod (tailLaw rate)) Set.univ).prod (expMeasure rate) := by
    simpa only [Set.univ_prod_univ] using LCFSClockRestart.cond_prod_left (μ.prod (tailLaw rate)) (expMeasure rate) Set.univ
  rw [hTail] at hClock
  exact hClock

/-- Normalizing a finite event branch conditions on that entire branch.
It changes the history distribution, not the law or independence of the
residual clock and all still-unused future gaps. -/
theorem finite_history_conditional_joint_law (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (hc : Measurable threshold) (hn : ∀ h, 0 ≤ threshold h)
    (complete : H → H) (hd : Measurable complete) (arrive : H × ℝ → H) (ha : Measurable arrive)
    (events : List Bool) :
    ProbabilityTheory.cond (runEvents threshold complete arrive events (source rate μ)) Set.univ =
      source rate (ProbabilityTheory.cond (historyLaw rate threshold complete arrive events μ) Set.univ) := by
  have := historyLaw_sfinite μ hr threshold complete arrive events
  rw [finite_history_joint_law μ hr threshold hc hn complete hd arrive ha events, normalize_source _ hr]

def historySet (s : Set H) : Set (Sample H) := {pair | pair.1.1 ∈ s}

theorem source_restrict_history (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate) (s : Set H) :
    (source rate μ).restrict (historySet s) = source rate (μ.restrict s) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hSet : historySet s = (s ×ˢ (Set.univ : Set Tail)) ×ˢ (Set.univ : Set ℝ) := by
    ext pair
    simp [historySet]
  rw [hSet, source, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

/-- A finite branch stops exactly at its end: every earlier history is
outside the terminal set, and its final history is inside. -/
def stoppedBranch (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H) (terminal : Set H) :
    List Bool → Measure (Sample H) → Measure (Sample H)
  | [], law => law.restrict (historySet terminal)
  | arrival :: rest, law => stoppedBranch threshold complete arrive terminal rest
      (stepLaw threshold complete arrive arrival (law.restrict (historySet terminalᶜ)))

def stoppedHistoryBranch (rate : ℝ) (threshold : H → ℝ) (complete : H → H)
    (arrive : H × ℝ → H) (terminal : Set H) : List Bool → Measure H → Measure H
  | [], μ => μ.restrict terminal
  | arrival :: rest, μ => stoppedHistoryBranch rate threshold complete arrive terminal rest
      (posterior rate threshold complete arrive arrival (μ.restrict terminalᶜ))

theorem stopped_branch_joint_law (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (hc : Measurable threshold) (hn : ∀ h, 0 ≤ threshold h)
    (complete : H → H) (hd : Measurable complete) (arrive : H × ℝ → H) (ha : Measurable arrive)
    (terminal : Set H) (events : List Bool) :
    stoppedBranch threshold complete arrive terminal events (source rate μ) =
      source rate (stoppedHistoryBranch rate threshold complete arrive terminal events μ) := by
  induction events generalizing μ with
  | nil => exact source_restrict_history μ hr terminal
  | cons arrival rest ih =>
    have := posterior_sfinite (μ.restrict terminalᶜ) hr threshold complete arrive arrival
    rw [stoppedBranch, source_restrict_history μ hr terminalᶜ,
      step_factorization _ hr threshold hc hn complete hd arrive ha arrival]
    exact ih _

theorem stopped_history_branch_sfinite (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H)
    (terminal : Set H) (events : List Bool) :
    SFinite (stoppedHistoryBranch rate threshold complete arrive terminal events μ) := by
  induction events generalizing μ with
  | nil => change SFinite (μ.restrict terminal); infer_instance
  | cons arrival rest ih =>
    have := posterior_sfinite (μ.restrict terminalᶜ) hr threshold complete arrive arrival
    exact ih _

/-- Sum over all possible finite first-terminal histories, retaining their
original probabilities instead of assuming a deterministic event count. -/
def stoppedLaw (rate : ℝ) (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H)
    (terminal : Set H) (μ : Measure H) : Measure (Sample H) :=
  Measure.sum (fun events : List Bool => stoppedBranch threshold complete arrive terminal events (source rate μ))

def stoppedHistoryLaw (rate : ℝ) (threshold : H → ℝ) (complete : H → H) (arrive : H × ℝ → H)
    (terminal : Set H) (μ : Measure H) : Measure H :=
  Measure.sum (fun events : List Bool => stoppedHistoryBranch rate threshold complete arrive terminal events μ)

/-- Joint restart at the random finite first-terminal event. The terminal
history distribution contains all stopping bias; the unused clock/source
is independent and has its original product law. -/
theorem stopped_joint_law (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (hc : Measurable threshold) (hn : ∀ h, 0 ≤ threshold h)
    (complete : H → H) (hd : Measurable complete) (arrive : H × ℝ → H) (ha : Measurable arrive)
    (terminal : Set H) :
    stoppedLaw rate threshold complete arrive terminal μ =
      source rate (stoppedHistoryLaw rate threshold complete arrive terminal μ) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  unfold stoppedLaw stoppedHistoryLaw
  simp_rw [stopped_branch_joint_law μ hr threshold hc hn complete hd arrive ha terminal]
  symm
  unfold source
  rw [Measure.prod_sum_left, Measure.prod_sum_left]

theorem stopped_conditional_joint_law (μ : Measure H) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (threshold : H → ℝ) (hc : Measurable threshold) (hn : ∀ h, 0 ≤ threshold h)
    (complete : H → H) (hd : Measurable complete) (arrive : H × ℝ → H) (ha : Measurable arrive)
    (terminal : Set H) :
    ProbabilityTheory.cond (stoppedLaw rate threshold complete arrive terminal μ) Set.univ =
      source rate (ProbabilityTheory.cond (stoppedHistoryLaw rate threshold complete arrive terminal μ) Set.univ) := by
  have hEach (events : List Bool) := stopped_history_branch_sfinite μ hr threshold complete arrive terminal events
  have : SFinite (stoppedHistoryLaw rate threshold complete arrive terminal μ) := by
    unfold stoppedHistoryLaw
    infer_instance
  rw [stopped_joint_law μ hr threshold hc hn complete hd arrive ha terminal, normalize_source _ hr]

namespace Queue
open LCFSResidualStack
open scoped ButterflyQueues.FiniteListSpace

/-- All observed arrival and completion epochs are retained, in reverse
chronological list order, together with the real clock and residual stack. -/
abbrev History := State × (ℝ × List (ℝ × Bool))

def threshold (history : History) : ℝ := LCFSClockRestart.serviceThreshold history.1

def complete (history : History) : History :=
  let time := history.2.1 + threshold history
  (history.1.drop 1, (time, (time, false) :: history.2.2))

def arrive (pair : History × ℝ) : History :=
  let time := pair.1.2.1 + pair.2
  (LCFSClockRestart.arrivalUpdate (pair.1.1, pair.2), (time, (time, true) :: pair.1.2.2))

def terminal : Set History := {history | history.1.length = 0}
def initial : History := ([1], (0, [(0, true)]))

theorem measurable_threshold : Measurable threshold :=
  LCFSClockRestart.measurable_serviceThreshold.comp measurable_fst

theorem measurable_complete : Measurable complete := by
  have hTime : Measurable (fun history : History => history.2.1 + threshold history) :=
    measurable_snd.fst.add measurable_threshold
  have hEvents : Measurable (fun history : History => (history.2.1 + threshold history, false) :: history.2.2) :=
    FiniteListSpace.measurable_cons.comp ((hTime.prodMk measurable_const).prodMk measurable_snd.snd)
  exact ((FiniteListSpace.measurable_drop 1).comp measurable_fst).prodMk (hTime.prodMk hEvents)

theorem measurable_arrive : Measurable arrive := by
  have hState : Measurable (fun pair : History × ℝ => LCFSClockRestart.arrivalUpdate (pair.1.1, pair.2)) :=
    LCFSClockRestart.measurable_arrivalUpdate.comp (measurable_fst.fst.prodMk measurable_snd)
  have hTime : Measurable (fun pair : History × ℝ => pair.1.2.1 + pair.2) :=
    measurable_fst.snd.fst.add measurable_snd
  have hEvents : Measurable (fun pair : History × ℝ => (pair.1.2.1 + pair.2, true) :: pair.1.2.2) :=
    FiniteListSpace.measurable_cons.comp ((hTime.prodMk measurable_const).prodMk measurable_fst.snd.snd)
  exact hState.prodMk (hTime.prodMk hEvents)

theorem measurableSet_terminal : MeasurableSet terminal :=
  measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_fst) measurable_const

/-- Full joint conditional restart after the first finite return to an
empty LCFS stack, retaining every observed event epoch. This theorem does
not assert that the total terminating mass is one, nor identify the parsed
busy tree's law with the Poisson/uniform construction. -/
theorem busy_history_conditional_restart {rate : ℝ} (hr : 0 < rate) :
    ProbabilityTheory.cond (stoppedLaw rate threshold complete arrive terminal (Measure.dirac initial)) Set.univ =
      source rate (ProbabilityTheory.cond
        (stoppedHistoryLaw rate threshold complete arrive terminal (Measure.dirac initial)) Set.univ) :=
  stopped_conditional_joint_law _ hr threshold measurable_threshold
    (fun history => LCFSClockRestart.serviceThreshold_nonneg history.1)
    complete measurable_complete arrive measurable_arrive terminal

end Queue

end ButterflyQueues.LCFSEventIteration
