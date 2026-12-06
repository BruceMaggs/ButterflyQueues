module
public import ButterflyQueues.PSVirtualService
public import ButterflyQueues.PSPhysicalTrace
public import ButterflyQueues.LCFSArrivalReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualDepartureTrace
open PSServiceDynamics
open PSRegularTrace (Evolution Step UnitBound)
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times)

def departureTimes (clock : NNReal) : List Action → List NNReal
  | [] => []
  | .service h :: rest => departureTimes (clock + h) rest
  | .arrival :: rest => departureTimes clock rest
  | .departure :: rest => clock :: departureTimes clock rest

theorem spent_peel (r v : NNReal) (rest : State) (hv : r ≤ v) (hmin : ∀ x ∈ rest, r ≤ x) :
    spent v (r :: rest) = nextCompletion (r :: rest) + spent (v - r) (drain r rest) := by
  change min r v + spent v rest = _
  rw [min_eq_left hv, spent_shift r v rest hv hmin]
  simp only [nextCompletion, head_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem filter_drain (r v : NNReal) (rest : State) (hv : r ≤ v) :
    (drain r rest).filter (fun x => x ≤ v - r) = (rest.filter (fun x => x ≤ v)).map (fun x => x - r) := by
  have hi (x : NNReal) : x - r ≤ v - r ↔ x ≤ v := by
    rw [tsub_le_iff_right, tsub_add_cancel_of_le hv]
  induction rest with
  | nil => rfl
  | cons x rest ih =>
      simp only [drain_cons, List.filter_cons, hi, List.map_cons]
      split_ifs <;> simp_all

/-- Exact completion epochs of an actual PS service interval, retaining
one event for each completed job, including simultaneous completions. -/
theorem service_trace (fuel : ℕ) (state : State) (hf : state.length ≤ fuel)
    (ho : state.Pairwise (· ≤ ·)) (hu : UnitBound state) (v : NNReal) :
    ∃ actions : List Action,
      Evolution state actions (serve (spent v state) state) ∧ elapsed actions = spent v state ∧
      (∀ clock, departureTimes clock actions =
        (state.filter (fun r => r ≤ v)).map (fun r => clock + spent r state)) ∧
      (∀ clock, times clock actions = []) := by
  induction fuel generalizing state v with
  | zero =>
      have he : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state
      exact ⟨[], Evolution.nil [], by simp [spent], by intro clock; rfl, by intro clock; rfl⟩
  | succ fuel ih =>
      cases state with
      | nil => exact ⟨[], Evolution.nil [], by simp [spent], by intro clock; rfl, by intro clock; rfl⟩
      | cons r rest =>
          have hmin := (List.pairwise_cons.mp ho).1
          have hall : ∀ x ∈ r :: rest, r ≤ x := by intro x hx; rcases List.mem_cons.mp hx with he | hx; exact he.ge; exact hmin x hx
          have hUnit : UnitBound (drain r rest) := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact tsub_le_self.trans (hu y (by simp [hy]))
          by_cases hv : r ≤ v
          · obtain ⟨actions, hActions, he, hd, ha⟩ := ih (drain r rest) (by simp_all)
              (drain_ordered r (List.pairwise_cons.mp ho).2) hUnit (v - r)
            have hs := spent_peel r v rest hv hmin
            have hc : nextCompletion (r :: rest) ≤ spent v (r :: rest) := by rw [hs]; exact le_self_add
            have hFlow := PSPhysicalTrace.flow_drain (r :: rest) (by simp) hu r hall
            have hCost : nextCompletion (r :: rest) = ((r :: rest).length : NNReal) * r := by simp [nextCompletion]
            rw [← hCost, drain_cons, tsub_self] at hFlow
            refine ⟨.service (nextCompletion (r :: rest)) :: .departure :: actions, ?_, ?_, ?_, ?_⟩
            · rw [serve_cons, ite_eq_left hc, hs, add_tsub_cancel_left]
              exact Evolution.cons (Step.service hFlow) (Evolution.cons (Step.departure _) hActions)
            · simp only [LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration, zero_add, he]
              exact hs.symm
            · intro clock
              simp only [departureTimes, hd, List.filter_cons, hv, ↓reduceIte, List.map_cons]
              congr 1
              · change clock + nextCompletion (r :: rest) = clock + spent r (r :: rest)
                rw [spent_before r (r :: rest) hall]
                rw [hCost]
              · rw [filter_drain r v rest hv, List.map_map]
                apply List.map_congr_left
                intro x hx
                have hxr := hmin x (List.mem_of_mem_filter hx)
                rw [spent_peel r x rest hxr hmin]
                simp only [Function.comp_apply]
                rw [add_assoc]
            · intro clock; simp only [times, ha]
          · have hvr : v < r := lt_of_not_ge hv
            have hsmall : ∀ x ∈ r :: rest, v < x := fun x hx => hvr.trans_le (hall x hx)
            have hs := spent_before v (r :: rest) (fun x hx => (hsmall x hx).le)
            have hFlow := PSPhysicalTrace.flow_drain (r :: rest) (by simp) hu v (fun x hx => (hsmall x hx).le)
            have hcost : spent v (r :: rest) < nextCompletion (r :: rest) := by
              rw [hs, nextCompletion, head_cons]
              exact mul_lt_mul_of_pos_left hvr (by simp)
            have hn : ((r :: rest).length : NNReal) ≠ 0 := by simp
            refine ⟨[.service (spent v (r :: rest))], ?_, by simp [LCFSStackReversal.Action.duration], ?_, ?_⟩
            · rw [serve_before_completion _ _ hcost, hs, mul_div_cancel_left₀ v hn]
              exact Evolution.cons (Step.service hFlow) (Evolution.nil _)
            · intro clock
              simp only [departureTimes]
              have he : (r :: rest).filter (fun x => x ≤ v) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro x hx
                simp [not_le.mpr (hsmall x hx)]
              rw [he]
              rfl
            · intro clock; rfl
end ButterflyQueues.PSVirtualDepartureTrace