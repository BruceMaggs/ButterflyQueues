module
public import ButterflyQueues.PSFlowSplit
public import ButterflyQueues.PSFiniteReconstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSFlowInterior
open PSRegularTrace

theorem before_positive {h : NNReal} {before after : State}
    (hf : Flow h before after) (hp : 0 < h) : ∀ r ∈ before, 0 < r := by
  cases hf with
  | idle => simp
  | busy h hn hb =>
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have hl : (0 : NNReal) < after.length := by
        exact_mod_cast List.length_pos_iff.mpr hn
      exact (div_pos hp hl).trans_le le_self_add

theorem after_lt_one {h : NNReal} {before after : State}
    (hf : Flow h before after) (hp : 0 < h) : ∀ r ∈ after, r < 1 := by
  cases hf with
  | idle => simp
  | busy h hn hb =>
      intro r hr
      have hl : (0 : NNReal) < after.length := by
        exact_mod_cast List.length_pos_iff.mpr hn
      have hShare : 0 < h / (after.length : NNReal) := div_pos hp hl
      have hBound := hb _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      exact (lt_add_of_pos_left r hShare).trans_le hBound

theorem interior {a b : NNReal} {before middle after : State}
    (hFirst : Flow a before middle) (hLast : Flow b middle after)
    (ha : 0 < a) (hb : 0 < b) : PSFiniteReconstruction.Interior middle := by
  intro r hr
  exact ⟨before_positive hLast hb r hr, after_lt_one hFirst ha r hr⟩
theorem split_interior {h : NNReal} {before after : State} (hf : Flow h before after)
    (t : NNReal) (hp : 0 < t) (ht : t < h) :
    ∃ middle, Flow t before middle ∧ Flow (h - t) middle after ∧
      PSFiniteReconstruction.Interior middle := by
  obtain ⟨middle, hFirst, hLast⟩ := PSFlowSplit.split hf t ht.le
  exact ⟨middle, hFirst, hLast, interior hFirst hLast hp (tsub_pos_of_lt ht)⟩
end ButterflyQueues.PSFlowInterior