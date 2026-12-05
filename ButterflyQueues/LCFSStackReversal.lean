module
public import ButterflyQueues.ConcreteLCFSNode

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSStackReversal
open LCFSResidualStack

/-- Remaining work and attained service are exchanged on unit jobs.
Outside the unit interval the map is extended by the identity. -/
def complement (r : ℝ≥0) : ℝ≥0 := if r ≤ 1 then 1 - r else r
def flip (stack : State) : State := stack.map complement

theorem complement_involutive : Function.Involutive complement := by
  intro r
  by_cases hr : r ≤ 1
  · have hc : 1 - r ≤ (1 : ℝ≥0) := tsub_le_self
    simp only [complement, ite_eq_left hr, ite_eq_left hc, tsub_tsub_cancel_of_le hr]
  · simp only [complement, ite_eq_right hr]

theorem measurable_complement : Measurable complement := by
  apply Measurable.ite (measurableSet_le measurable_id measurable_const)
  · exact measurable_const.sub measurable_id
  · exact measurable_id

theorem flip_involutive : Function.Involutive flip := by
  intro stack
  simp only [flip, List.map_map]
  have hId : complement ∘ complement = id := funext complement_involutive
  rw [hId, List.map_id]

theorem measurable_flip : Measurable flip :=
  FiniteListSpace.measurable_map _ measurable_id _ (measurable_complement.comp measurable_snd)

@[simp] theorem flip_nil : flip [] = [] := rfl
@[simp] theorem flip_cons (r : ℝ≥0) (stack : State) : flip (r :: stack) = complement r :: flip stack := rfl
@[simp] theorem complement_zero : complement 0 = 1 := by simp [complement]
@[simp] theorem complement_one : complement 1 = 0 := by simp [complement]
@[simp] theorem length_flip (stack : State) : (flip stack).length = stack.length := List.length_map complement

theorem complement_le_one {r : ℝ≥0} (hr : r ≤ 1) : complement r ≤ 1 := by
  rw [complement, ite_eq_left hr]
  exact tsub_le_self

theorem complement_flow (h r : ℝ≥0) (hBound : h + r ≤ 1) :
    h + complement (h + r) = complement r := by
  have hr : r ≤ 1 := (le_add_self).trans hBound
  rw [complement, ite_eq_left hBound, complement, ite_eq_left hr]
  apply NNReal.coe_injective
  rw [NNReal.coe_add, NNReal.coe_sub hBound, NNReal.coe_sub hr, NNReal.coe_add]
  ring

/-- One uninterrupted work-conserving service segment. Zero residuals
are retained at a completion boundary until the explicit departure step. -/
inductive Flow : ℝ≥0 → State → State → Prop
  | idle (h : ℝ≥0) : Flow h [] []
  | busy (h r : ℝ≥0) (rest : State) (hBound : h + r ≤ 1) :
      Flow h ((h + r) :: rest) (r :: rest)

theorem Flow.reversed {h : ℝ≥0} {before after : State} (hFlow : Flow h before after) :
    Flow h (flip after) (flip before) := by
  cases hFlow with
  | idle => exact Flow.idle h
  | busy r rest hBound =>
    have hEq := complement_flow h r hBound
    have hB : h + complement (h + r) ≤ 1 := hEq ▸ complement_le_one ((le_add_self).trans hBound)
    simpa only [flip_cons, hEq] using Flow.busy h (complement (h + r)) (flip rest) hB

inductive Action where
  | service (duration : ℝ≥0)
  | arrival
  | departure

def Action.reversed : Action → Action
  | .service h => .service h
  | .arrival => .departure
  | .departure => .arrival

inductive Step : State → Action → State → Prop
  | service {h before after} (flow : Flow h before after) : Step before (.service h) after
  | arrival (stack : State) : Step stack .arrival (1 :: stack)
  | departure (stack : State) : Step (0 :: stack) .departure stack

theorem Step.reversed {before after : State} {action : Action} (h : Step before action after) :
    Step (flip after) action.reversed (flip before) := by
  cases h with
  | service flow => exact Step.service flow.reversed
  | arrival => simpa only [flip_cons, complement_one, Action.reversed] using Step.departure (flip before)
  | departure => simpa only [flip_cons, complement_zero, Action.reversed] using Step.arrival (flip after)


/-- A finite chronological sequence of service and boundary events. -/
inductive Evolution : State → List Action → State → Prop
  | nil (stack : State) : Evolution stack [] stack
  | cons {before middle after action actions}
      (step : Step before action middle) (tail : Evolution middle actions after) :
      Evolution before (action :: actions) after

theorem Evolution.append {a b c : State} {first second : List Action}
    (hFirst : Evolution a first b) (hSecond : Evolution b second c) :
    Evolution a (first ++ second) c := by
  induction hFirst with
  | nil => exact hSecond
  | cons step tail ih => exact Evolution.cons step (ih hSecond)

def reverseActions (actions : List Action) : List Action := actions.reverse.map Action.reversed

theorem Evolution.reversed {before after : State} {actions : List Action}
    (h : Evolution before actions after) :
    Evolution (flip after) (reverseActions actions) (flip before) := by
  induction h with
  | nil stack => exact Evolution.nil (flip stack)
  | cons step tail ih =>
    have hLast := Evolution.cons step.reversed (Evolution.nil _)
    simpa only [reverseActions, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      using ih.append hLast

def Action.duration : Action → ℝ≥0
  | .service h => h
  | _ => 0

def elapsed (actions : List Action) : ℝ≥0 := (actions.map Action.duration).sum

@[simp] theorem elapsed_nil : elapsed [] = 0 := rfl
@[simp] theorem elapsed_cons (action : Action) (actions : List Action) :
    elapsed (action :: actions) = action.duration + elapsed actions := rfl

theorem elapsed_append (first second : List Action) : elapsed (first ++ second) = elapsed first + elapsed second := by
  simp only [elapsed, List.map_append, List.sum_append]

/-- The actual multi-completion service operator decomposes into finite
head-service and departure steps, with exactly the given elapsed time. -/
theorem serve_trace (stack : State) (hUnit : ∀ r ∈ stack, r ≤ 1) (h : ℝ≥0) :
    ∃ actions : List Action, Evolution stack actions (serve h stack) ∧ elapsed actions = h := by
  induction stack generalizing h with
  | nil =>
    exact ⟨[.service h], Evolution.cons (Step.service (Flow.idle h)) (Evolution.nil []), by simp [Action.duration]⟩
  | cons r rest ih =>
    have hr : r ≤ 1 := hUnit r (List.mem_cons_self ..)
    have hRest : ∀ r ∈ rest, r ≤ 1 := fun x hx => hUnit x (List.mem_cons_of_mem _ hx)
    by_cases hDone : r ≤ h
    · obtain ⟨actions, hActions, hElapsed⟩ := ih hRest (h - r)
      have hFlow : Flow r (r :: rest) (0 :: rest) := by
        simpa only [add_zero] using Flow.busy r 0 rest (by simpa only [add_zero] using hr)
      refine ⟨.service r :: .departure :: actions, ?_, ?_⟩
      · simpa only [serve, ite_eq_left hDone] using
          Evolution.cons (Step.service hFlow) (Evolution.cons (Step.departure rest) hActions)
      · simp only [elapsed_cons, Action.duration, zero_add, hElapsed]
        exact add_tsub_cancel_of_le hDone
    · have hLe : h ≤ r := le_of_lt (lt_of_not_ge hDone)
      have hEq : h + (r - h) = r := add_tsub_cancel_of_le hLe
      have hFlow : Flow h (r :: rest) ((r - h) :: rest) := by
        simpa only [hEq] using Flow.busy h (r - h) rest (by rw [hEq]; exact hr)
      refine ⟨[.service h], ?_, by simp [Action.duration]⟩
      simpa only [serve, ite_eq_right hDone] using Evolution.cons (Step.service hFlow) (Evolution.nil _)

/-- The existing LCFS arrival update has a concrete reversible trace. -/
theorem arrive_trace (stack : State) (hUnit : ∀ r ∈ stack, r ≤ 1) (h : ℝ≥0) :
    ∃ actions : List Action, Evolution stack actions (arrive h stack) ∧ elapsed actions = h := by
  obtain ⟨actions, hActions, hElapsed⟩ := serve_trace stack hUnit h
  refine ⟨actions ++ [.arrival], hActions.append (Evolution.cons (Step.arrival _) (Evolution.nil _)), ?_⟩
  simp only [elapsed_append, elapsed_cons, Action.duration, elapsed_nil, add_zero, hElapsed]

/-- Every finite source-driven queue run admits a finite primitive trace;
its reversal acts on the entire stack, including every suspended job. -/
theorem run_trace (initial : State) (hUnit : ∀ r ∈ initial, r ≤ 1) (gaps : ℕ → ℝ≥0) (n : ℕ) :
    ∃ actions : List Action, Evolution initial actions (run initial gaps n) ∧
      Evolution (flip (run initial gaps n)) (reverseActions actions) (flip initial) := by
  have hForward : ∃ actions : List Action, Evolution initial actions (run initial gaps n) := by
    induction n with
    | zero => exact ⟨[], Evolution.nil initial⟩
    | succ n ih =>
      obtain ⟨actions, hActions⟩ := ih
      obtain ⟨next, hNext, _⟩ := arrive_trace (run initial gaps n) (run_unit_bound hUnit gaps n) (gaps n)
      exact ⟨actions ++ next, hActions.append hNext⟩
  obtain ⟨actions, hActions⟩ := hForward
  exact ⟨actions, hActions, hActions.reversed⟩
end ButterflyQueues.LCFSStackReversal
