module
public import ButterflyQueues.LCFSTimedReversal
public import ButterflyQueues.SymmetricService
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSRegularTrace
open LCFSStackReversal (Action reverseActions elapsed)
abbrev State := List NNReal

def UnitBound (state : State) : Prop := ∀ r ∈ state, r ≤ 1

/-- Reflect residual work and reverse age order. -/
def flip (state : State) : State := state.reverse.map LCFSStackReversal.complement

@[simp] theorem length_flip (state : State) : (flip state).length = state.length := by simp [flip]
@[simp] theorem flip_nil : flip [] = [] := rfl
@[simp] theorem flip_cons (r : NNReal) (state : State) :
    flip (r :: state) = flip state ++ [LCFSStackReversal.complement r] := by simp [flip]
@[simp] theorem flip_append (a b : State) : flip (a ++ b) = flip b ++ flip a := by simp [flip]

theorem flip_involutive : Function.Involutive flip := by
  intro state
  simp only [flip, ← List.map_reverse, List.reverse_reverse, List.map_map]
  have h : LCFSStackReversal.complement ∘ LCFSStackReversal.complement = id :=
    funext LCFSStackReversal.complement_involutive
  rw [h, List.map_id]

theorem flip_unit {state : State} (h : UnitBound state) : UnitBound (flip state) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact LCFSStackReversal.complement_le_one (h x (List.mem_reverse.mp hx))

/-- Going backward across a service segment adds exactly h/n to each
of n residuals; the forward PS flow subtracts that amount from each. -/
def load (h : NNReal) (after : State) : State :=
  after.map (fun r => h / (after.length : NNReal) + r)

@[simp] theorem length_load (h : NNReal) (state : State) : (load h state).length = state.length := by simp [load]

theorem unit_of_load {h : NNReal} {after : State} (hb : UnitBound (load h after)) : UnitBound after := by
  intro r hr
  exact le_add_self.trans (hb _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem load_flip (h : NNReal) (after : State) (hb : UnitBound (load h after)) :
    load h (flip (load h after)) = flip after := by
  have hLen : (flip (load h after)).length = after.length := by simp
  simp only [load, hLen, flip, ← List.map_reverse, List.length_map, List.length_reverse, List.map_map]
  apply List.map_congr_left
  intro r hr
  exact LCFSStackReversal.complement_flow (h / (after.length : NNReal)) _
    (hb _ (List.mem_map.mpr ⟨r, List.mem_reverse.mp hr, rfl⟩))

inductive Flow : NNReal → State → State → Prop
  | idle (h : NNReal) : Flow h [] []
  | busy (h : NNReal) (after : State) (hn : after ≠ []) (hb : UnitBound (load h after)) :
      Flow h (load h after) after

theorem Flow.reversed {h : NNReal} {before after : State} (hf : Flow h before after) :
    Flow h (flip after) (flip before) := by
  cases hf with
  | idle => exact Flow.idle h
  | busy after hn hb =>
      have hNew : flip (load h after) ≠ [] := by
        intro he
        have hl := congrArg List.length he
        simp only [length_flip, length_load, List.length_nil] at hl
        exact hn (List.length_eq_zero_iff.mp hl)
      have hBound : UnitBound (load h (flip (load h after))) := by
        rw [load_flip h after hb]
        exact flip_unit (unit_of_load hb)
      have hs := Flow.busy h (flip (load h after)) hNew hBound
      rw [load_flip h after hb] at hs
      exact hs

inductive Step : State → Action → State → Prop
  | service {h before after} (flow : Flow h before after) : Step before (.service h) after
  | arrival (state : State) : Step state .arrival (state ++ [1])
  | departure (state : State) : Step (0 :: state) .departure state

theorem Step.reversed {before after : State} {action : Action} (hs : Step before action after) :
    Step (flip after) action.reversed (flip before) := by
  cases hs with
  | service flow => exact Step.service flow.reversed
  | arrival =>
      simpa [flip, LCFSStackReversal.Action.reversed] using Step.departure (flip before)
  | departure =>
      simpa [LCFSStackReversal.Action.reversed] using Step.arrival (flip after)

inductive Evolution : State → List Action → State → Prop
  | nil (state : State) : Evolution state [] state
  | cons {before middle after action actions}
      (step : Step before action middle) (tail : Evolution middle actions after) :
      Evolution before (action :: actions) after

theorem Evolution.append {a b c : State} {first second : List Action}
    (hFirst : Evolution a first b) (hSecond : Evolution b second c) :
    Evolution a (first ++ second) c := by
  induction hFirst with
  | nil => exact hSecond
  | cons step tail ih => exact Evolution.cons step (ih hSecond)

theorem Evolution.reversed {before after : State} {actions : List Action}
    (h : Evolution before actions after) :
    Evolution (flip after) (reverseActions actions) (flip before) := by
  induction h with
  | nil state => exact Evolution.nil (flip state)
  | cons step tail ih =>
      have hLast := Evolution.cons step.reversed (Evolution.nil _)
      simpa only [reverseActions, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        using ih.append hLast

/-- Full timed observations reverse as point patterns: every arrival is
exchanged with a departure at the reflected time. -/
theorem timed_reversal {before after : State} {actions : List Action}
    (h : Evolution before actions after) :
    Evolution (flip after) (reverseActions actions) (flip before) ∧
      LCFSTimedReversal.observe 0 (reverseActions actions) =
        ((LCFSTimedReversal.observe 0 actions).reverse).map (LCFSTimedReversal.reflect (elapsed actions)) :=
  ⟨h.reversed, LCFSTimedReversal.observe_reverse actions⟩
end ButterflyQueues.PSRegularTrace