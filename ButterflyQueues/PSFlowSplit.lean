module
public import ButterflyQueues.PSRegularTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSFlowSplit
open PSRegularTrace

theorem load_add (a b : NNReal) (state : State) : load a (load b state) = load (a + b) state := by
  simp only [load, List.length_map, List.map_map]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply, add_div]
  ac_rfl

theorem load_unit_of_le {a b : NNReal} {state : State} (hab : a ≤ b)
    (hb : UnitBound (load b state)) : UnitBound (load a state) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact (add_le_add (div_le_div_of_nonneg_right hab (bot_le : (0 : NNReal) ≤ state.length)) (le_refl x)).trans
    (hb _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

theorem split {h : NNReal} {before after : State} (hf : Flow h before after)
    (t : NNReal) (ht : t ≤ h) :
    ∃ middle, Flow t before middle ∧ Flow (h - t) middle after := by
  cases hf with
  | idle => exact ⟨[], Flow.idle t, Flow.idle (h - t)⟩
  | busy h hn hb =>
      have hBound := load_unit_of_le (tsub_le_self : h - t ≤ h) hb
      have hFirst : UnitBound (load t (load (h - t) after)) := by
        rw [load_add, add_tsub_cancel_of_le ht]
        exact hb
      have hNonempty : load (h - t) after ≠ [] := by
        intro he
        have hl := congrArg List.length he
        rw [length_load, List.length_nil] at hl
        exact hn (List.length_eq_zero_iff.mp hl)
      refine ⟨load (h - t) after, ?_, Flow.busy _ after hn hBound⟩
      have he := Flow.busy t (load (h - t) after) hNonempty hFirst
      rwa [load_add, add_tsub_cancel_of_le ht] at he
end ButterflyQueues.PSFlowSplit