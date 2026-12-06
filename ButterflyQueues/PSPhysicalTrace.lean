module
public import ButterflyQueues.PSServiceDynamics
public import ButterflyQueues.PSRegularTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSPhysicalTrace
open PSRegularTrace
open PSServiceDynamics (serve serveSteps drain head nextCompletion)
open LCFSStackReversal (Action elapsed)

theorem flow_drain (state : State) (hn : state ≠ []) (hUnit : UnitBound state)
    (amount : NNReal) (hAmount : ∀ r ∈ state, amount ≤ r) :
    Flow ((state.length : NNReal) * amount) state (drain amount state) := by
  have hLen : (state.length : NNReal) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hn).ne'
  have hLoad : load ((state.length : NNReal) * amount) (drain amount state) = state := by
    simp only [load, PSServiceDynamics.length_drain, drain, List.length_map, List.map_map]
    have hDiv : (state.length : NNReal) * amount / (state.length : NNReal) = amount := by field_simp
    simp only [hDiv, Function.comp_def]
    conv_rhs => rw [← List.map_id state]
    apply List.map_congr_left
    intro r hr
    exact add_tsub_cancel_of_le (hAmount r hr)
  have hNonempty : drain amount state ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [PSServiceDynamics.length_drain, List.length_nil] at hl
    exact hn (List.length_eq_zero_iff.mp hl)
  have hBound : UnitBound (load ((state.length : NNReal) * amount) (drain amount state)) := by
    rw [hLoad]
    exact hUnit
  have hf := Flow.busy ((state.length : NNReal) * amount) (drain amount state) hNonempty hBound
  rw [hLoad] at hf
  exact hf

theorem serveSteps_trace (fuel : ℕ) (state : State) (hFuel : state.length ≤ fuel)
    (hOrder : state.Pairwise (· ≤ ·)) (hUnit : UnitBound state) (h : NNReal) :
    ∃ actions : List Action, Evolution state actions (serveSteps fuel h state) ∧ elapsed actions = h := by
  induction fuel generalizing state h with
  | zero =>
      have hs : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state
      exact ⟨[.service h], Evolution.cons (Step.service (Flow.idle h)) (Evolution.nil []), by simp [LCFSStackReversal.Action.duration]⟩
  | succ fuel ih =>
      cases state with
      | nil =>
          exact ⟨[.service h], Evolution.cons (Step.service (Flow.idle h)) (Evolution.nil []), by simp [LCFSStackReversal.Action.duration]⟩
      | cons r rest =>
          have hMin : ∀ x ∈ r :: rest, r ≤ x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact le_rfl
            · exact (List.pairwise_cons.mp hOrder).1 x hx
          have hRestUnit : UnitBound (drain r rest) := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact tsub_le_self.trans (hUnit y (List.mem_cons_of_mem _ hy))
          have hCost : nextCompletion (r :: rest) = ((r :: rest).length : NNReal) * r := by
            rw [nextCompletion, PSServiceDynamics.head_cons]
          by_cases hDone : nextCompletion (r :: rest) ≤ h
          · obtain ⟨actions, hActions, hElapsed⟩ := ih (drain r rest) (by simp_all)
              (PSServiceDynamics.drain_ordered _ (List.pairwise_cons.mp hOrder).2) hRestUnit (h - nextCompletion (r :: rest))
            have hFlow := flow_drain (r :: rest) (by simp) hUnit r hMin
            rw [← hCost] at hFlow
            have hDrain : drain r (r :: rest) = 0 :: drain r rest := by simp [drain]
            rw [hDrain] at hFlow
            refine ⟨.service (nextCompletion (r :: rest)) :: .departure :: actions, ?_, ?_⟩
            · change Evolution (r :: rest) _ (if (r :: rest).length = 0 then [] else
                if nextCompletion (r :: rest) ≤ h then _ else _)
              rw [ite_eq_right (by simp), ite_eq_left hDone]
              exact Evolution.cons (Step.service hFlow) (Evolution.cons (Step.departure _) hActions)
            · simp only [LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration, zero_add, hElapsed]
              exact add_tsub_cancel_of_le hDone
          · have hCount : (0 : NNReal) < ((r :: rest).length : NNReal) := by simp
            have hBound : h / ((r :: rest).length : NNReal) ≤ r := by
              apply (div_le_iff₀ hCount).mpr
              rw [mul_comm]
              exact (le_of_lt (lt_of_not_ge hDone)).trans_eq hCost
            have hEach : ∀ x ∈ r :: rest, h / ((r :: rest).length : NNReal) ≤ x :=
              fun x hx => hBound.trans (hMin x hx)
            have hFlow := flow_drain (r :: rest) (by simp) hUnit _ hEach
            have hCancel : ((r :: rest).length : NNReal) * (h / ((r :: rest).length : NNReal)) = h := by field_simp
            rw [hCancel] at hFlow
            refine ⟨[.service h], ?_, by simp [LCFSStackReversal.Action.duration]⟩
            change Evolution (r :: rest) _ (if (r :: rest).length = 0 then [] else
              if nextCompletion (r :: rest) ≤ h then _ else _)
            rw [ite_eq_right (by simp), ite_eq_right hDone]
            exact Evolution.cons (Step.service hFlow) (Evolution.nil _)

theorem serve_trace (state : State) (hOrder : state.Pairwise (· ≤ ·)) (hUnit : UnitBound state) (h : NNReal) :
    ∃ actions : List Action, Evolution state actions (serve h state) ∧ elapsed actions = h :=
  serveSteps_trace _ _ le_rfl hOrder hUnit h

/-- The trace reversal applies to the actual multi-completion PS evaluator. -/
theorem serve_trace_reversed (state : State) (hOrder : state.Pairwise (· ≤ ·)) (hUnit : UnitBound state) (h : NNReal) :
    ∃ actions : List Action, Evolution state actions (serve h state) ∧ elapsed actions = h ∧
      Evolution (flip (serve h state)) (LCFSStackReversal.reverseActions actions) (flip state) := by
  obtain ⟨actions, hActions, hElapsed⟩ := serve_trace state hOrder hUnit h
  exact ⟨actions, hActions, hElapsed, hActions.reversed⟩
end ButterflyQueues.PSPhysicalTrace