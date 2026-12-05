module
public import ButterflyQueues.LCFSStackReversal

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTimedReversal
open LCFSStackReversal

abbrev Event := ℝ × Bool

def emissions (time : ℝ) : Action → List Event
  | .service _ => []
  | .arrival => [(time, true)]
  | .departure => [(time, false)]

def observe (time : ℝ) : List Action → List Event
  | [] => []
  | action :: actions => emissions time action ++ observe (time + action.duration) actions

def shift (h : ℝ) (event : Event) : Event := (event.1 + h, event.2)
def reflect (length : ℝ) (event : Event) : Event := (length - event.1, !event.2)

theorem observe_shift (time h : ℝ) (actions : List Action) :
    observe (time + h) actions = (observe time actions).map (shift h) := by
  induction actions generalizing time with
  | nil => rfl
  | cons action actions ih =>
    cases action with
    | service duration =>
      simp only [observe, emissions, List.nil_append, Action.duration]
      rw [show time + h + (duration : ℝ) = time + duration + h by ring, ih]
    | arrival => simp [observe, emissions, Action.duration, ih, shift]
    | departure => simp [observe, emissions, Action.duration, ih, shift]

theorem observe_append (time : ℝ) (first second : List Action) :
    observe time (first ++ second) = observe time first ++ observe (time + elapsed first) second := by
  induction first generalizing time with
  | nil => simp [observe]
  | cons action actions ih =>
    simp only [List.cons_append, observe, ih, List.append_assoc, elapsed_cons, NNReal.coe_add]
    rw [add_assoc]

theorem elapsed_reverse (actions : List Action) : elapsed (reverseActions actions) = elapsed actions := by
  unfold elapsed reverseActions
  rw [List.map_map, List.map_reverse]
  have hDur : Action.duration ∘ Action.reversed = Action.duration := by
    funext action
    cases action <;> rfl
  rw [hDur, List.sum_reverse]

/-- Reversing the full service trace reflects every event time and swaps
arrival with departure. No packet is identified merely by arrival rank. -/
theorem observe_reverse (actions : List Action) :
    observe 0 (reverseActions actions) = ((observe 0 actions).reverse).map (reflect (elapsed actions)) := by
  induction actions with
  | nil => rfl
  | cons action actions ih =>
    cases action with
    | service duration =>
      simp only [reverseActions, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        Action.reversed, observe_append, observe, emissions, List.nil_append, List.append_nil,
        Action.duration, elapsed_cons, NNReal.coe_add, zero_add] at *
      rw [ih]
      have hShift := observe_shift 0 (duration : ℝ) actions
      rw [zero_add] at hShift
      rw [hShift]
      simp only [← List.map_reverse, List.map_map]
      congr 1
      funext event
      apply Prod.ext
      · simp only [Function.comp_apply, reflect, shift]
        ring
      · rfl
    | arrival =>
      simp only [reverseActions, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        Action.reversed, observe_append, observe, emissions, List.append_nil,
        List.singleton_append, Action.duration, elapsed_cons, zero_add, NNReal.coe_zero,
        List.reverse_cons, List.map_append, List.map_cons, List.map_nil, reflect, sub_zero,
        Bool.not_true] at *
      rw [show elapsed (List.map Action.reversed actions.reverse) = elapsed actions from elapsed_reverse actions]
      exact congrArg (fun rest => rest ++ [(↑(elapsed actions), false)]) ih
    | departure =>
      simp only [reverseActions, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        Action.reversed, observe_append, observe, emissions, List.append_nil,
        List.singleton_append, Action.duration, elapsed_cons, zero_add, NNReal.coe_zero,
        List.reverse_cons, List.map_append, List.map_cons, List.map_nil, reflect, sub_zero,
        Bool.not_false] at *
      rw [show elapsed (List.map Action.reversed actions.reverse) = elapsed actions from elapsed_reverse actions]
      exact congrArg (fun rest => rest ++ [(↑(elapsed actions), true)]) ih


/-- A cut through a finite queue trace is reflected with its full stack
complemented; prefix and suffix exchange roles, including their clocks. -/
theorem cut_reversal {initial middle final : LCFSResidualStack.State} {first second : List Action}
    (hFirst : Evolution initial first middle) (hSecond : Evolution middle second final) :
    Evolution (flip final) (reverseActions second) (flip middle) ∧
      Evolution (flip middle) (reverseActions first) (flip initial) ∧
      elapsed (reverseActions second) = elapsed second ∧
      elapsed (reverseActions first) = elapsed first ∧
      observe 0 (reverseActions (first ++ second)) =
        (observe 0 (first ++ second)).reverse.map (reflect (elapsed (first ++ second))) :=
  ⟨hSecond.reversed, hFirst.reversed, elapsed_reverse second, elapsed_reverse first, observe_reverse _⟩
end ButterflyQueues.LCFSTimedReversal
