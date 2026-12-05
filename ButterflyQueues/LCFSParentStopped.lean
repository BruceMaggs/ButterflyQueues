module
public import ButterflyQueues.LCFSParentKernel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSParentStopped
open LCFSEventIteration LCFSParserProcess

def terminal : Set Run := {sample | sample.1.1 ∈ LCFSParserProcess.terminal}

theorem measurableSet_terminal : MeasurableSet terminal :=
  LCFSParserProcess.measurableSet_terminal.preimage measurable_fst.fst

def choice (sample : Run) : Bool := by
  classical
  exact if sample ∈ LCFSParentKernel.preemptionSet then true else false

theorem measurable_choice : Measurable choice :=
  Measurable.ite LCFSParentKernel.measurableSet_preemptionSet measurable_const measurable_const

def move (b : Bool) : Run → Run := if b then LCFSParentReturn.childReturn else next

theorem measurable_move (b : Bool) : Measurable (move b) := by
  cases b
  · exact measurable_next
  · exact LCFSParentReturn.measurable_childReturn

def step : Run → Run := BinaryStoppedProcess.step terminal choice move

theorem next_fixed {sample : Run} (h : sample ∈ terminal) : next sample = sample := by
  change sample.1.1 ∈ LCFSParserProcess.terminal at h
  simp only [next, h, ↓reduceIte]

theorem returnIndex_spec {sample : Run}
    (h : ∃ n, (next^[n]) sample ∈ terminal) :
    returned sample ∈ terminal ∧ ∀ n < returnIndex sample, (next^[n]) sample ∉ terminal := by
  classical
  have hIndex : returnIndex sample = Nat.find h := Nat.nth_zero_of_exists h
  constructor
  · unfold returned
    rw [hIndex]
    exact Nat.find_spec h
  · intro n hn
    rw [hIndex] at hn
    exact Nat.find_min h hn

theorem terminal_iterate_fixed {sample : Run} (h : sample ∈ terminal) (n : ℕ) :
    (next^[n]) sample = sample := Function.iterate_fixed (next_fixed h) n

theorem terminal_iterate_eq_returned {sample : Run} {n : ℕ}
    (hn : (next^[n]) sample ∈ terminal) : (next^[n]) sample = returned sample := by
  have hReturn := returnIndex_spec ⟨n, hn⟩
  have hLe : returnIndex sample ≤ n := by
    by_contra hNot
    exact hReturn.2 n (by omega) hn
  have hSum : n = (n - returnIndex sample) + returnIndex sample := by omega
  rw [hSum, Function.iterate_add_apply]
  exact terminal_iterate_fixed hReturn.1 _

def stride (sample : Run) : ℕ :=
  if choice sample then LCFSParserProcess.returnIndex (LCFSParentReturn.freshInput sample.1.2) + 1 else 1

theorem stride_pos (sample : Run) : 0 < stride sample := by
  unfold stride
  split_ifs <;> omega

/-- Each accelerated step is at least one genuine chronological event,
even on exceptional inputs where the child's stopping map defaults. -/
theorem step_eq_iterate (sample : Run) : step sample = (next^[stride sample]) sample := by
  classical
  by_cases ht : sample ∈ terminal
  · rw [step, BinaryStoppedProcess.step, ite_eq_left ht]
    exact (terminal_iterate_fixed ht _).symm
  · unfold step BinaryStoppedProcess.step
    rw [ite_eq_right ht]
    cases hb : choice sample <;>
      simp only [move, stride, hb, Bool.false_eq_true, ↓reduceIte,
        LCFSParentReturn.childReturn, Function.iterate_succ_apply, Function.iterate_zero_apply]

def eventCount (sample : Run) : ℕ → ℕ
  | 0 => 0
  | n + 1 => eventCount sample n + stride ((step^[n]) sample)

theorem eventCount_ge (sample : Run) (n : ℕ) : n ≤ eventCount sample n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => have := stride_pos ((step^[n]) sample); simp only [eventCount]; omega

theorem iterate_eq_events (sample : Run) (n : ℕ) :
    (step^[n]) sample = (next^[eventCount sample n]) sample := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_eq_iterate, ih, ← Function.iterate_add_apply]
    congr 1
    simp only [eventCount, ih]
    omega

theorem terminates_of_events {sample : Run} (h : ∃ n, (next^[n]) sample ∈ terminal) :
    ∃ n, (step^[n]) sample ∈ terminal := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [iterate_eq_events]
  have hLe := eventCount_ge sample n
  have hSum : eventCount sample n = (eventCount sample n - n) + n := by omega
  rw [hSum, Function.iterate_add_apply, terminal_iterate_fixed hn]
  exact hn

theorem ae_event_terminates {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ sample ∂source (rate : ℝ) (Measure.dirac initial),
      ∃ n, (next^[n]) sample ∈ terminal := by
  have hP : MeasurableSet {sample : Run | ∃ n, (next^[n]) sample ∈ terminal} := by
    have hSet : {sample : Run | ∃ n, (next^[n]) sample ∈ terminal} =
        ⋃ n : ℕ, (next^[n]) ⁻¹' terminal := by ext sample; simp
    rw [hSet]
    exact MeasurableSet.iUnion (fun n => measurableSet_terminal.preimage (measurable_next.iterate n))
  have hStart := (project_source_preserving (show (0 : ℝ) < rate from hr)).comp
    (LCFSTermination.sourceSample_preserving hr)
  rw [← hStart.map_eq, ae_map_iff hStart.measurable.aemeasurable hP]
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
  obtain ⟨n, hn, _⟩ := LCFSTermination.source_busy_terminates gaps (hg 0)
  refine ⟨n, ?_⟩
  change ((next^[n]) (project (LCFSTermination.sourceSample gaps))).1.1 ∈ LCFSParserProcess.terminal
  rw [← project_source_iterate gaps (hg 0) n, terminal_project]
  exact hn

theorem ae_terminates {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ sample ∂source (rate : ℝ) (Measure.dirac initial),
      ∃ n, (step^[n]) sample ∈ terminal :=
  (ae_event_terminates hr hRate).mono (fun _ h => terminates_of_events h)

theorem returned_eq_endpoint (word : List Bool) (sample : Run)
    (h : sample ∈ BinaryStoppedProcess.domain terminal choice move word) :
    returned sample = BinaryStoppedProcess.endpoint move word sample := by
  have hEnd := BinaryStoppedProcess.endpoint_eq_iterate terminal choice move word h
  have hDone := (BinaryStoppedProcess.domain_first_return terminal choice move word h).1
  rw [← step, iterate_eq_events] at hEnd hDone
  exact (terminal_iterate_eq_returned hDone).symm.trans hEnd.symm

/-- The full finite macro-branch sum is the actual source-driven stopped
law. No branch-mass or parent-termination assumption is introduced. -/
theorem sum_branches_eq_returnedLaw {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Measure.sum (fun word : List Bool => BinaryStoppedProcess.branch terminal choice move word
      (source (rate : ℝ) (Measure.dirac initial))) = LCFSParserProcess.returnedLaw (rate : ℝ) := by
  apply BinaryStoppedProcess.sum_branches_eq_stopped_map terminal measurableSet_terminal
    choice measurable_choice move measurable_move _ returned measurable_returned
  · exact ae_terminates hr hRate
  · exact returned_eq_endpoint

end ButterflyQueues.LCFSParentStopped
