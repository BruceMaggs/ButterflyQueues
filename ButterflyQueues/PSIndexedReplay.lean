module
public import ButterflyQueues.PSArrivalReplay
public import ButterflyQueues.PSReplayInput
public import ButterflyQueues.PSFiniteReconstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSIndexedReplay
open PSServiceDynamics PSArrivalDynamics PSArrivalReplay
open PSNormalization (Good)

theorem arrive_zero_serve (s : State) (hs : Good s) (t : NNReal) :
    arrive 0 (serve t s) = arrive t s := by
  unfold arrive
  rw [PSServiceDynamics.serve_add s hs.1, add_zero]

theorem driven_last (xs : List NNReal) (clock : NNReal) (s : State) (hs : Good s) (time endpoint : NNReal) :
    driven clock s (xs ++ [time]) endpoint =
      serve (endpoint - time) (arrive 0 (driven clock s xs time)) := by
  induction xs generalizing clock s with
  | nil =>
      simp only [List.nil_append, driven]
      rw [arrive_zero_serve s hs]
  | cons x xs ih =>
      simp only [List.cons_append, driven]
      exact ih x (arrive (x - clock) s)
        ⟨arrive_ordered _ hs.1 hs.2, PSArrivalDynamics.run_unit_bound hs.2 (fun _ => x - clock) 1⟩

theorem driven_epochs (epochs : ℕ → NNReal) (n : ℕ) (endpoint : NNReal) :
    driven 0 [] ((List.range (n + 1)).map epochs) endpoint =
      serve (endpoint - epochs n) (run [1] (fun k => epochs (k + 1) - epochs k) n) := by
  induction n generalizing endpoint with
  | zero => simp [List.range_succ, driven, arrive, run]
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton,
        driven_last _ 0 [] (by simp [Good, PSRegularTrace.UnitBound]), ih]
      rw [arrive_zero_serve _ ⟨run_ordered (by simp) (by simp [PSRegularTrace.UnitBound]) _ _,
        run_unit_bound (by simp [PSRegularTrace.UnitBound]) _ _⟩]
      rfl
theorem reconstruct_epochs (epochs : ℕ → NNReal) (hm : Monotone epochs) (n : ℕ) (endpoint : NNReal) :
    PSFiniteReconstruction.reconstruct endpoint
      (FiniteCounting.counting ((List.range (n + 1)).map (fun k => (epochs k : ℝ)))) =
      serve (endpoint - epochs n) (run [1] (fun k => epochs (k + 1) - epochs k) n) := by
  have hSorted : ((List.range (n + 1)).map (fun k => (epochs k : ℝ))).SortedLE := by
    apply List.sortedLE_iff_pairwise.mpr
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun hij => NNReal.coe_le_coe.mpr (hm hij.le))
  unfold PSFiniteReconstruction.reconstruct
  rw [FinitePointDecoder.decode_counting _ hSorted]
  simp only [List.map_map, Function.comp_def, Real.toNNReal_coe]
  exact driven_epochs epochs n endpoint
theorem real_sub {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x.toNNReal - y.toNNReal = (x - y).toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (hy.trans hxy), Real.coe_toNNReal _ hy,
    Real.coe_toNNReal _ (sub_nonneg.mpr hxy), max_eq_left (sub_nonneg.mpr hxy)]

theorem reconstruct_real_epochs (epochs : ℕ → ℝ) (hm : Monotone epochs) (hp : ∀ k, 0 ≤ epochs k)
    (n : ℕ) (endpoint : ℝ) (hEnd : epochs n ≤ endpoint) :
    PSFiniteReconstruction.reconstruct endpoint.toNNReal
      (FiniteCounting.counting (List.ofFn (fun j : Fin (n + 1) => epochs j))) =
      serve (endpoint - epochs n).toNNReal (run [1] (fun k => (epochs (k + 1) - epochs k).toNNReal) n) := by
  have hList : List.ofFn (fun j : Fin (n + 1) => epochs j) = (List.range (n + 1)).map epochs := by
    simpa using List.ofFn_getElem_eq_map (List.range (n + 1)) epochs
  have hCoe : (fun k => ((epochs k).toNNReal : ℝ)) = epochs := funext (fun k => Real.coe_toNNReal _ (hp k))
  have he := reconstruct_epochs (fun k => (epochs k).toNNReal)
    (fun i j hij => Real.toNNReal_mono (hm hij)) n endpoint.toNNReal
  rw [hCoe, real_sub (hp n) hEnd] at he
  have hGap : (fun k => (epochs (k + 1)).toNNReal - (epochs k).toNNReal) =
      (fun k => (epochs (k + 1) - epochs k).toNNReal) :=
    funext (fun k => real_sub (hp k) (hm (by omega)))
  rw [hGap] at he
  rw [hList]
  exact he
end ButterflyQueues.PSIndexedReplay