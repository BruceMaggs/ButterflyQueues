module
public import ButterflyQueues.LCFSTimedReversal

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSRegularTrace
open LCFSResidualStack LCFSStackReversal

/-- Away from event boundaries every present job has received strictly
positive service and has strictly positive work remaining. -/
def Interior (stack : State) : Prop := ∀ r ∈ stack, 0 < r ∧ r < 1

def Boundary : State → Prop
  | [] => True
  | r :: rest => r ≤ 1 ∧ Interior rest

theorem interior_cons {r : ℝ≥0} {rest : State} :
    Interior (r :: rest) ↔ (0 < r ∧ r < 1) ∧ Interior rest := by
  simp only [Interior, List.forall_mem_cons]

theorem Interior.boundary {stack : State} (h : Interior stack) : Boundary stack := by
  cases stack with
  | nil => trivial
  | cons r rest => exact ⟨(interior_cons.mp h).1.2.le, (interior_cons.mp h).2⟩

theorem Interior.flip {stack : State} (h : Interior stack) : Interior (flip stack) := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hsPos, hsOne⟩ := h s hs
  rw [complement, ite_eq_left hsOne.le]
  exact ⟨tsub_pos_of_lt hsOne, tsub_lt_self zero_lt_one hsPos⟩

theorem Interior.serve {stack : State} (h : Interior stack) (elapsed : ℝ≥0) :
    Interior (serve elapsed stack) := by
  induction stack generalizing elapsed with
  | nil => simp [Interior, LCFSResidualStack.serve]
  | cons r rest ih =>
    obtain ⟨hr, hRest⟩ := interior_cons.mp h
    by_cases hDone : r ≤ elapsed
    · simpa only [LCFSResidualStack.serve, ite_eq_left hDone] using ih hRest (elapsed - r)
    · rw [LCFSResidualStack.serve, ite_eq_right hDone, interior_cons]
      exact ⟨⟨tsub_pos_of_lt (lt_of_not_ge hDone), lt_of_le_of_lt tsub_le_self hr.2⟩, hRest⟩

theorem Boundary.serve_interior {stack : State} (h : Boundary stack) {elapsed : ℝ≥0}
    (hElapsed : 0 < elapsed) : Interior (serve elapsed stack) := by
  cases stack with
  | nil => simp [Interior, LCFSResidualStack.serve]
  | cons r rest =>
    by_cases hDone : r ≤ elapsed
    · simpa only [LCFSResidualStack.serve, ite_eq_left hDone] using h.2.serve (elapsed - r)
    · rw [LCFSResidualStack.serve, ite_eq_right hDone, interior_cons]
      exact ⟨⟨tsub_pos_of_lt (lt_of_not_ge hDone),
        (tsub_lt_self (hElapsed.trans (lt_of_not_ge hDone)) hElapsed).trans_le h.1⟩, h.2⟩

theorem Interior.normalize {stack : State} (h : Interior stack) : LCFSResidualStack.serve 0 stack = stack := by
  cases stack with
  | nil => rfl
  | cons r rest => simp only [LCFSResidualStack.serve, ite_eq_right (not_le.mpr (h r (List.mem_cons_self ..)).1), tsub_zero]

/-- The regular version retains strict interior residuals for suspended
jobs; this condition is preserved by time reversal. -/
inductive RFlow : ℝ≥0 → State → State → Prop
  | idle (h : ℝ≥0) : RFlow h [] []
  | busy (h r : ℝ≥0) (rest : State) (hBound : h + r ≤ 1) (hRest : Interior rest) :
      RFlow h ((h + r) :: rest) (r :: rest)

inductive RStep : State → Action → State → Prop
  | service {h before after} (flow : RFlow h before after) : RStep before (.service h) after
  | arrival (stack : State) (h : Interior stack) : RStep stack .arrival (1 :: stack)
  | departure (stack : State) (h : Interior stack) : RStep (0 :: stack) .departure stack

theorem RFlow.reversed {h : ℝ≥0} {before after : State} (flow : RFlow h before after) :
    RFlow h (flip after) (flip before) := by
  cases flow with
  | idle => exact RFlow.idle h
  | busy r rest hBound hRest =>
    have hEq := complement_flow h r hBound
    have hB : h + complement (h + r) ≤ 1 := hEq ▸ complement_le_one ((le_add_self).trans hBound)
    simpa only [flip_cons, hEq] using RFlow.busy h (complement (h + r)) (flip rest) hB hRest.flip

theorem RStep.reversed {before after : State} {action : Action} (step : RStep before action after) :
    RStep (flip after) action.reversed (flip before) := by
  cases step with
  | service flow => exact RStep.service flow.reversed
  | arrival =>
    rename_i hInt
    simpa only [flip_cons, complement_one, Action.reversed] using RStep.departure (flip before) (Interior.flip hInt)
  | departure =>
    rename_i hInt
    simpa only [flip_cons, complement_zero, Action.reversed] using RStep.arrival (flip after) (Interior.flip hInt)

inductive REvolution : State → List Action → State → Prop
  | nil (stack : State) : REvolution stack [] stack
  | cons {before middle after action actions}
      (step : RStep before action middle) (tail : REvolution middle actions after) :
      REvolution before (action :: actions) after

theorem REvolution.append {a b c : State} {first second : List Action}
    (hFirst : REvolution a first b) (hSecond : REvolution b second c) :
    REvolution a (first ++ second) c := by
  induction hFirst with
  | nil => exact hSecond
  | cons step tail ih => exact REvolution.cons step (ih hSecond)

theorem REvolution.reversed {before after : State} {actions : List Action}
    (h : REvolution before actions after) :
    REvolution (flip after) (reverseActions actions) (flip before) := by
  induction h with
  | nil stack => exact REvolution.nil (flip stack)
  | cons step tail ih =>
    simpa only [reverseActions, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      using ih.append (REvolution.cons step.reversed (REvolution.nil _))


/-- Decomposition of the actual service operator into regular steps. -/
theorem serve_trace (stack : State) (hBoundary : Boundary stack) (elapsed : ℝ≥0) :
    ∃ actions : List Action, REvolution stack actions (LCFSResidualStack.serve elapsed stack) ∧
      LCFSStackReversal.elapsed actions = elapsed := by
  induction stack generalizing elapsed with
  | nil =>
    exact ⟨[.service elapsed], REvolution.cons (RStep.service (RFlow.idle elapsed)) (REvolution.nil []), by simp [Action.duration]⟩
  | cons r rest ih =>
    by_cases hDone : r ≤ elapsed
    · obtain ⟨actions, hActions, hElapsed⟩ := ih hBoundary.2.boundary (elapsed - r)
      have hFlow : RFlow r (r :: rest) (0 :: rest) := by
        simpa only [add_zero] using RFlow.busy r 0 rest (by simpa only [add_zero] using hBoundary.1) hBoundary.2
      refine ⟨.service r :: .departure :: actions, ?_, ?_⟩
      · simpa only [LCFSResidualStack.serve, ite_eq_left hDone] using
          REvolution.cons (RStep.service hFlow) (REvolution.cons (RStep.departure rest hBoundary.2) hActions)
      · simp only [elapsed_cons, Action.duration, zero_add, hElapsed]
        exact add_tsub_cancel_of_le hDone
    · have hEq : elapsed + (r - elapsed) = r := add_tsub_cancel_of_le (le_of_lt (lt_of_not_ge hDone))
      have hFlow : RFlow elapsed (r :: rest) ((r - elapsed) :: rest) := by
        simpa only [hEq] using RFlow.busy elapsed (r - elapsed) rest (by rw [hEq]; exact hBoundary.1) hBoundary.2
      refine ⟨[.service elapsed], ?_, by simp [Action.duration]⟩
      simpa only [LCFSResidualStack.serve, ite_eq_right hDone] using
        REvolution.cons (RStep.service hFlow) (REvolution.nil _)

theorem arrive_trace (stack : State) (hBoundary : Boundary stack) {elapsed : ℝ≥0} (hPos : 0 < elapsed) :
    ∃ actions : List Action, REvolution stack actions (arrive elapsed stack) ∧
      LCFSStackReversal.elapsed actions = elapsed := by
  obtain ⟨actions, hActions, hElapsed⟩ := serve_trace stack hBoundary elapsed
  have hInterior := hBoundary.serve_interior hPos
  refine ⟨actions ++ [.arrival], hActions.append (REvolution.cons (RStep.arrival _ hInterior) (REvolution.nil _)), ?_⟩
  simp only [elapsed_append, elapsed_cons, Action.duration, elapsed_nil, add_zero, hElapsed]

/-- Positive interarrival times ensure regularity of every actual finite run. -/
theorem run_trace (initial : State) (hInitial : Boundary initial) (gaps : ℕ → ℝ≥0)
    (hGaps : ∀ n, 0 < gaps n) (n : ℕ) :
    ∃ actions : List Action, REvolution initial actions (run initial gaps n) ∧
      Boundary (run initial gaps n) ∧
      LCFSStackReversal.elapsed actions = ∑ i ∈ Finset.range n, gaps i := by
  induction n with
  | zero => exact ⟨[], REvolution.nil initial, hInitial, by simp⟩
  | succ n ih =>
    obtain ⟨actions, hActions, hBoundary, hElapsed⟩ := ih
    obtain ⟨next, hNext, hNextElapsed⟩ := arrive_trace _ hBoundary (hGaps n)
    refine ⟨actions ++ next, hActions.append hNext, ⟨le_rfl, hBoundary.serve_interior (hGaps n)⟩, ?_⟩
    rw [elapsed_append, hElapsed, hNextElapsed, Finset.sum_range_succ]

/-- Service and explicit zero-boundary removal agree after normalization. -/
theorem flow_normalize {elapsed : ℝ≥0} {before after : State} (flow : Flow elapsed before after) :
    LCFSResidualStack.serve elapsed before = LCFSResidualStack.serve 0 after := by
  cases flow with
  | idle => rfl
  | busy r rest hBound =>
    by_cases hr : r = 0
    · subst r
      simp [LCFSResidualStack.serve]
    · have hPos : 0 < r := pos_iff_ne_zero.mpr hr
      have hLt : elapsed < elapsed + r := lt_add_of_pos_right _ hPos
      simp only [LCFSResidualStack.serve, ite_eq_right (not_le.mpr hLt), add_tsub_cancel_left,
        ite_eq_right (not_le.mpr hPos), tsub_zero]

def execute : Action → State → State
  | .service h, stack => LCFSResidualStack.serve h stack
  | .arrival, stack => arrive 0 stack
  | .departure, stack => stack

def replay (initial : State) : List Action → State
  | [] => initial
  | action :: actions => replay (execute action initial) actions

theorem RFlow.forget {h : ℝ≥0} {before after : State} (flow : RFlow h before after) : Flow h before after := by
  cases flow with
  | idle => exact Flow.idle _
  | busy r rest hBound hRest => exact Flow.busy _ r rest hBound

/-- Each regular primitive step agrees with the actual arrival-driven
state update after eliminating completion-boundary zeros. -/
theorem RStep.execute {before after : State} {action : Action} (step : RStep before action after) :
    execute action (LCFSResidualStack.serve 0 before) = LCFSResidualStack.serve 0 after := by
  cases step with
  | service flow =>
    change LCFSResidualStack.serve _ (LCFSResidualStack.serve 0 _) = _
    rw [LCFSResidualStack.serve_add, zero_add]
    exact flow_normalize flow.forget
  | arrival =>
    rename_i hInterior
    rw [hInterior.normalize]
    simp [LCFSRegularTrace.execute, arrive, hInterior.normalize, LCFSResidualStack.serve]
  | departure =>
    simp [LCFSRegularTrace.execute, LCFSResidualStack.serve]

/-- The regular trace's full residual stack is determined by the genuine
service/arrival interpreter; departures are observational boundary steps. -/
theorem REvolution.replay {before after : State} {actions : List Action}
    (h : REvolution before actions after) :
    replay (LCFSResidualStack.serve 0 before) actions = LCFSResidualStack.serve 0 after := by
  induction h with
  | nil => rfl
  | cons step tail ih =>
    change LCFSRegularTrace.replay (LCFSRegularTrace.execute _ (LCFSResidualStack.serve 0 _)) _ = _
    rw [step.execute]
    exact ih
end ButterflyQueues.LCFSRegularTrace
