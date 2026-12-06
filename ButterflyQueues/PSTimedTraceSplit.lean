module
public import ButterflyQueues.PSFlowSplit
public import ButterflyQueues.PSTraceLocation
public import ButterflyQueues.PSVirtualScheduleTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSTimedTraceSplit
open PSRegularTrace
open LCFSStackReversal (Action elapsed elapsed_cons)

open LCFSArrivalReplay (times)
open PSVirtualDepartureTrace (departureTimes)
open LCFSTimedReversal (observe emissions)
def Records (actions first last : List Action) (t : NNReal) : Prop := ∀ clock : ℝ,
  observe clock actions = observe clock first ++ observe (clock + (t : ℝ)) last

theorem records_prepend {actions first last : List Action} {t : NNReal}
    (hr : Records actions first last t) (a : Action) :
    Records (a :: actions) (a :: first) last (a.duration + t) := by
  intro clock
  simp only [observe, List.append_assoc, NNReal.coe_add]
  rw [hr (clock + a.duration)]
  simp only [add_assoc]
theorem split {before after : State} {actions : List Action}
    (ha : Evolution before actions after) (t : NNReal) (ht : t ≤ elapsed actions) :
    ∃ middle first last, Evolution before first middle ∧ Evolution middle last after ∧
      elapsed first = t ∧ elapsed last = elapsed actions - t ∧ Records actions first last t := by
  induction ha generalizing t with
  | nil state =>
      have he : t = 0 := le_antisymm ht bot_le
      subst t
      exact ⟨state, [], [], Evolution.nil _, Evolution.nil _, rfl, by simp, by intro clock; simp [observe]⟩
  | @cons before middle after action actions hs tail ih =>
      have hLate (hl : action.duration ≤ t) :
          ∃ middle' first last, Evolution before first middle' ∧ Evolution middle' last after ∧
            elapsed first = t ∧ elapsed last = elapsed (action :: actions) - t ∧
            Records (action :: actions) first last t := by
        have hRem : t - action.duration ≤ elapsed actions := by
          apply (tsub_le_iff_right).mpr
          simpa only [elapsed_cons, add_comm] using ht
        obtain ⟨mid, first, last, hFirst, hLast, heFirst, heLast, hRec⟩ := ih (t - action.duration) hRem
        refine ⟨mid, action :: first, last, Evolution.cons hs hFirst, hLast, ?_, ?_, ?_⟩
        · rw [elapsed_cons, heFirst, add_tsub_cancel_of_le hl]
        · rw [heLast, elapsed_cons]
          apply NNReal.eq
          simp only [NNReal.coe_sub_def, NNReal.coe_add]
          have hr : (action.duration : ℝ) ≤ t := by exact_mod_cast hl
          rw [max_eq_left (sub_nonneg.mpr hr)]
          congr 1
          ring
        · have he := records_prepend hRec action
          rwa [add_tsub_cancel_of_le hl] at he
      cases hs with
      | arrival state => exact hLate bot_le
      | departure state => exact hLate bot_le
      | service hf =>
          rename_i before middle h
          by_cases he : t ≤ h
          · obtain ⟨mid, hf1, hf2⟩ := PSFlowSplit.split hf t he
            refine ⟨mid, [.service t], .service (h - t) :: actions,
              Evolution.cons (Step.service hf1) (Evolution.nil _),
              Evolution.cons (Step.service hf2) tail, ?_, ?_, ?_⟩
            · simp [Action.duration]
            · simp only [elapsed_cons, Action.duration]
              simpa only [add_comm] using (add_tsub_assoc_of_le he (elapsed actions)).symm
            · intro clock
              simp only [observe, emissions, Action.duration, List.nil_append, List.append_nil]
              have htR : (t : ℝ) ≤ h := by exact_mod_cast he
              have hc : clock + (t : ℝ) + ((h - t : NNReal) : ℝ) = clock + h := by
                rw [NNReal.coe_sub_def, max_eq_left (sub_nonneg.mpr htR)]
                ring
              rw [hc]
          · exact hLate (le_of_not_ge he)
theorem split_interior {actions : List Action} (ha : Evolution [] actions [])
    (t : NNReal) (hp : 0 < t) (ht : t < elapsed actions)
    (hn : t ∉ PSTraceLocation.boundaries actions) :
    ∃ state first last, Evolution [] first state ∧ Evolution state last [] ∧
      elapsed first = t ∧ elapsed last = elapsed actions - t ∧
      PSFiniteReconstruction.Interior state ∧ Records actions first last t := by
  obtain ⟨before, after, initialPart, lastPart, h, u, hWord, hBefore, hFlow, hAfter, hTime, hu, huh⟩ :=
    PSTraceLocation.locate ha t hp ht hn
  obtain ⟨state, hFirst, hLast, hi⟩ := PSFlowInterior.split_interior hFlow u hu huh
  let first := initialPart ++ [.service u]
  let last := .service (h - u) :: lastPart
  have hf : Evolution [] first state :=
    hBefore.append (Evolution.cons (Step.service hFirst) (Evolution.nil _))
  have hl : Evolution state last [] := Evolution.cons (Step.service hLast) hAfter
  have he : elapsed first = t := by
    simp only [first, LCFSStackReversal.elapsed_append, elapsed_cons, Action.duration,
      LCFSStackReversal.elapsed_nil, add_zero]
    exact hTime.symm
  refine ⟨state, first, last, hf, hl, he, ?_, hi, ?_⟩
  · dsimp only [last]
    rw [elapsed_cons, Action.duration, hWord, LCFSStackReversal.elapsed_append,
      elapsed_cons, Action.duration, hTime]
    apply NNReal.eq
    have huR : (u : ℝ) ≤ h := by exact_mod_cast huh.le
    have hLastNonneg := (elapsed lastPart).coe_nonneg
    have hTotal : (elapsed initialPart : ℝ) + u ≤ (elapsed initialPart : ℝ) + (h + (elapsed lastPart : ℝ)) := by linarith
    simp only [NNReal.coe_add, NNReal.coe_sub_def]
    rw [max_eq_left (sub_nonneg.mpr huR), max_eq_left (sub_nonneg.mpr hTotal)]
    ring
  · intro clock
    rw [hWord]
    simp only [first, last, LCFSTimedReversal.observe_append, observe, emissions, Action.duration,
      List.nil_append, List.append_nil]
    have huR : (u : ℝ) ≤ h := by exact_mod_cast huh.le
    have hc : clock + (t : ℝ) + ((h - u : NNReal) : ℝ) = clock + (elapsed initialPart : ℝ) + h := by
      rw [hTime, NNReal.coe_add, NNReal.coe_sub_def, max_eq_left (sub_nonneg.mpr huR)]
      ring
    rw [hc]
end ButterflyQueues.PSTimedTraceSplit