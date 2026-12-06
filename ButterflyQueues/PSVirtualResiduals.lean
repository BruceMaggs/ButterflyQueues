module
public import ButterflyQueues.PSVirtualEvolution
public import ButterflyQueues.PSServiceRegularity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualResiduals
open PSServiceDynamics PSVirtualEvolution

theorem serve_zero_filter (state : State) (ho : state.Pairwise (· ≤ ·)) :
    serve 0 state = state.filter (fun r => 0 < r) := by
  induction state with
  | nil => rfl
  | cons r rest ih =>
      by_cases hr : r = 0
      · subst r
        rw [PSNormalization.serve_zero_cons_zero, ih (List.pairwise_cons.mp ho).2]
        simp
      · have hp : 0 < r := pos_iff_ne_zero.mpr hr
        have hall : ∀ x ∈ r :: rest, 0 < x := by
          intro x hx
          rcases List.mem_cons.mp hx with he | hx
          · simpa only [he] using hp
          · exact hp.trans_le ((List.pairwise_cons.mp ho).1 x hx)
        rw [PSServiceDynamics.serve_zero hall]
        symm
        apply List.filter_eq_self.mpr
        intro x hx
        simp [hall x hx]

theorem spent_filter (state : State) (v : NNReal) :
    spent v (state.filter (fun r => 0 < r)) = spent v state := by
  induction state with
  | nil => rfl
  | cons r rest ih =>
      by_cases hr : r = 0
      · subst r; simpa [spent] using ih
      · have hp : 0 < r := pos_iff_ne_zero.mpr hr
        simp only [List.filter_cons, hp, decide_true, ↓reduceIte, spent, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]

theorem spent_normalize (state : State) (ho : state.Pairwise (· ≤ ·)) (v : NNReal) :
    spent v (serve 0 state) = spent v state := by
  rw [serve_zero_filter state ho]
  exact spent_filter state v

def live (born : List NNReal) (s : NNReal) : List NNReal := born.filter (fun b => s < b + 1)

theorem normalized_residuals (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (s : NNReal)
    (hb : ∀ b ∈ born, b ≤ s) :
    serve 0 (residuals born s) = (live born s).map (fun b => 1 - (s - b)) := by
  rw [serve_zero_filter _ (residuals_ordered ho s)]
  unfold residuals live
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro b h
  change decide (0 < 1 - (s - b)) = decide (s < b + 1)
  simp only [tsub_pos_iff_lt, tsub_lt_iff_left (hb b h)]

theorem clock_completion (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (s b : NNReal)
    (hb : ∀ a ∈ born, a ≤ s) (hl : s < b + 1) (hbs : b ≤ s) :
    clock born s + spent (1 - (s - b)) (serve 0 (residuals born s)) = clock born (b + 1) := by
  rw [spent_normalize _ (residuals_ordered ho s)]
  have hR : s + (1 - (s - b)) = b + 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub (by exact (tsub_lt_iff_left hbs).mpr hl |>.le),
      NNReal.coe_sub hbs, NNReal.coe_one, NNReal.coe_add, NNReal.coe_one]
    ring
  rw [← clock_add born s (1 - (s - b)) hb, hR]
end ButterflyQueues.PSVirtualResiduals