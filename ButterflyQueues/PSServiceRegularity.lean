module
public import ButterflyQueues.PSArrivalDynamics
public import ButterflyQueues.PSServiceSemigroup
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSServiceDynamics

theorem serve_empty_of_sum_le (fuel : ℕ) (state : State) (hf : state.length ≤ fuel)
    (ho : state.Pairwise (· ≤ ·)) (elapsed : NNReal) (ht : state.sum ≤ elapsed) : serve elapsed state = [] := by
  induction fuel generalizing state elapsed with
  | zero =>
      have he : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state; rfl
  | succ fuel ih =>
      cases state with
      | nil => rfl
      | cons r rest =>
          have hSum := sum_drain_tail r rest (List.pairwise_cons.mp ho).1
          have hTotal : (drain r rest).sum + nextCompletion (r :: rest) ≤ elapsed := by
            simpa only [nextCompletion, head_cons, List.length_cons, hSum, List.sum_cons] using hSum.le.trans ht
          have hCost : nextCompletion (r :: rest) ≤ elapsed :=
            (le_add_of_nonneg_left (show (0 : NNReal) ≤ (drain r rest).sum from bot_le)).trans hTotal
          rw [serve_cons, ite_eq_left hCost]
          exact ih _ (by simp_all) (drain_ordered r (List.pairwise_cons.mp ho).2) _
            ((le_tsub_iff_right hCost).mpr hTotal)

theorem serve_positive_aux (fuel : ℕ) (state : State) (hf : state.length ≤ fuel)
    (ho : state.Pairwise (· ≤ ·)) (elapsed : NNReal) : ∀ r ∈ serve elapsed state, 0 < r := by
  induction fuel generalizing state elapsed with
  | zero =>
      have he : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state; simp
  | succ fuel ih =>
      cases state with
      | nil => simp
      | cons r rest =>
          rw [serve_cons]
          split_ifs with hc
          · exact ih _ (by simp_all) (drain_ordered r (List.pairwise_cons.mp ho).2) _
          · have hdiv : elapsed / ((r :: rest).length : NNReal) < r := by
              apply (div_lt_iff₀ (show (0 : NNReal) < ((r :: rest).length : NNReal) by simp)).mpr
              have he : elapsed < nextCompletion (r :: rest) := lt_of_not_ge hc
              simpa only [nextCompletion, head_cons, mul_comm] using he
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            apply tsub_pos_iff_lt.mpr
            apply hdiv.trans_le
            rcases List.mem_cons.mp hy with he | hy
            · exact he.ge
            · exact (List.pairwise_cons.mp ho).1 y hy

theorem serve_positive {state : State} (ho : state.Pairwise (· ≤ ·)) (elapsed : NNReal) :
    ∀ r ∈ serve elapsed state, 0 < r := serve_positive_aux state.length state le_rfl ho elapsed
end ButterflyQueues.PSServiceDynamics
namespace ButterflyQueues.PSArrivalDynamics
open PSServiceDynamics

theorem sum_run_succ (gaps : ℕ → NNReal) (n : ℕ) :
    (run [1] gaps (n + 1)).sum = (run [1] gaps n).sum - gaps n + 1 :=
  workload_succ [1] (by simp) (by simp [PSRegularTrace.UnitBound]) gaps n

theorem run_positive (gaps : ℕ → NNReal) (n : ℕ) : ∀ r ∈ run [1] gaps n, 0 < r := by
  cases n with
  | zero => simp [run]
  | succ n =>
      intro r hr
      change r ∈ serve (gaps n) (run [1] gaps n) ++ [1] at hr
      rcases List.mem_append.mp hr with h | h
      · exact serve_positive (run_ordered (by simp) (by simp [PSRegularTrace.UnitBound]) gaps n) _ r h
      · have he : r = 1 := by simpa using h
        rw [he]; exact zero_lt_one
end ButterflyQueues.PSArrivalDynamics