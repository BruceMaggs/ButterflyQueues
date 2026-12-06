module
public import ButterflyQueues.PSNormalization
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSServiceDynamics

def spent (amount : NNReal) (state : State) : NNReal := (state.map (fun r => min r amount)).sum

theorem min_shift (r x v : NNReal) (hx : r ≤ x) (hv : r ≤ v) :
    min x v = r + min (x - r) (v - r) := by
  by_cases h : x ≤ v
  · rw [min_eq_left h, min_eq_left (tsub_le_tsub_right h r), add_tsub_cancel_of_le hx]
  · rw [min_eq_right (le_of_not_ge h), min_eq_right (tsub_le_tsub_right (le_of_not_ge h) r),
      add_tsub_cancel_of_le hv]

theorem spent_shift (r v : NNReal) (state : State) (hv : r ≤ v) (hs : ∀ x ∈ state, r ≤ x) :
    spent v state = (state.length : NNReal) * r + spent (v - r) (drain r state) := by
  induction state with
  | nil => simp [spent, drain]
  | cons x rest ih =>
      have hx := hs x (by simp)
      have ht : ∀ y ∈ rest, r ≤ y := fun y hy => hs y (by simp [hy])
      simp only [spent, List.map_cons, List.sum_cons] at ih ⊢
      rw [min_shift r x v hx hv, ih ht]
      simp only [drain_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      ring

theorem spent_before (v : NNReal) (state : State) (hs : ∀ x ∈ state, v ≤ x) :
    spent v state = (state.length : NNReal) * v := by
  unfold spent
  have he : state.map (fun r => min r v) = state.map (fun _ => v) := by
    apply List.map_congr_left
    intro r hr
    exact min_eq_right (hs r hr)
  rw [he]
  simp

/-- Virtual service and physical PS evaluation agree, including simultaneous
completions: each residual loses the virtual amount, and zeros are removed. -/
theorem serve_spent (fuel : ℕ) (state : State) (hf : state.length ≤ fuel)
    (hs : state.Pairwise (· ≤ ·)) (v : NNReal) :
    serve (spent v state) state = serve 0 (drain v state) := by
  induction fuel generalizing state v with
  | zero =>
      have he : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state
      rfl
  | succ fuel ih =>
      cases state with
      | nil => rfl
      | cons r rest =>
          have hrest := (List.pairwise_cons.mp hs).2
          have hmin := (List.pairwise_cons.mp hs).1
          by_cases hv : r ≤ v
          · have hspent : spent v (r :: rest) = nextCompletion (r :: rest) +
                spent (v - r) (drain r rest) := by
              change min r v + spent v rest = _
              rw [min_eq_left hv, spent_shift r v rest hv hmin]
              simp only [nextCompletion, head_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              ring
            rw [serve_cons, if_pos (by rw [hspent]; exact le_self_add), hspent,
              add_tsub_cancel_left]
            rw [ih (drain r rest) (by simp_all) (drain_ordered r hrest)]
            rw [drain_drain, add_tsub_cancel_of_le hv]
            rw [drain_cons, tsub_eq_zero_of_le hv, PSNormalization.serve_zero_cons_zero]
          · have hvr : v < r := lt_of_not_ge hv
            have hall : ∀ x ∈ r :: rest, v < x := by
              intro x hx
              rcases List.mem_cons.mp hx with he | he
              · subst x; exact hvr
              · exact hvr.trans_le (hmin x he)
            rw [spent_before v (r :: rest) (fun x hx => (hall x hx).le)]
            have hcost : ((r :: rest).length : NNReal) * v < nextCompletion (r :: rest) := by
              unfold nextCompletion
              rw [head_cons]
              exact mul_lt_mul_of_pos_left hvr (by simp)
            rw [serve_before_completion _ _ hcost]
            have hn : ((r :: rest).length : NNReal) ≠ 0 := by simp
            rw [mul_div_cancel_left₀ v hn]
            symm
            apply serve_zero
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact tsub_pos_iff_lt.mpr (hall y hy)
end ButterflyQueues.PSServiceDynamics