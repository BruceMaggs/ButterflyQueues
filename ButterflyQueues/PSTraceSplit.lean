module
public import ButterflyQueues.PSFlowSplit
public import ButterflyQueues.PSVirtualScheduleTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSTraceSplit
open PSRegularTrace
open LCFSStackReversal (Action elapsed elapsed_cons)

open LCFSArrivalReplay (times)
open PSVirtualDepartureTrace (departureTimes)
def Records (actions first last : List Action) (t : NNReal) : Prop := ∀ clock,
  times clock actions = times clock first ++ times (clock + t) last ∧
  departureTimes clock actions = departureTimes clock first ++ departureTimes (clock + t) last

theorem records_prepend {actions first last : List Action} {t : NNReal}
    (hr : Records actions first last t) (a : Action) :
    Records (a :: actions) (a :: first) last (a.duration + t) := by
  intro clock
  cases a with
  | service h => simpa only [times, departureTimes, Action.duration, add_assoc] using hr (clock + h)
  | arrival =>
      obtain ⟨hi, hd⟩ := hr clock
      simp only [times, departureTimes, Action.duration, zero_add, List.cons_append, hi, hd]
      exact ⟨trivial, trivial⟩
  | departure =>
      obtain ⟨hi, hd⟩ := hr clock
      simp only [times, departureTimes, Action.duration, zero_add, List.cons_append, hi, hd]
      exact ⟨trivial, trivial⟩

theorem split {before after : State} {actions : List Action}
    (ha : Evolution before actions after) (t : NNReal) (ht : t ≤ elapsed actions) :
    ∃ middle first last, Evolution before first middle ∧ Evolution middle last after ∧
      elapsed first = t ∧ elapsed last = elapsed actions - t ∧ Records actions first last t := by
  induction ha generalizing t with
  | nil state =>
      have he : t = 0 := le_antisymm ht bot_le
      subst t
      exact ⟨state, [], [], Evolution.nil _, Evolution.nil _, rfl, by simp, by intro clock; simp [Records, times, departureTimes]⟩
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
              simp only [times, departureTimes, List.nil_append]
              rw [add_assoc, add_tsub_cancel_of_le he]
              exact ⟨rfl, rfl⟩
          · exact hLate (le_of_not_ge he)
end ButterflyQueues.PSTraceSplit