module
public import ButterflyQueues.StationaryBlockMeans
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.StationaryLevelMeans
open Butterfly ButterflyDecomposition ClippedPopulation PoissonFifoLimits StationaryPrefixRecurrence
variable {rate : NNReal} {p : unitInterval}

theorem same_dimension_recurrence (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 1) :
    mean (k + 1) hr hp hp' hLoad (n + 1) (by omega) ≤
      (∑ _v : Address (k + 2), nodeBound rate p) + mean (k + 1) hr hp hp' hLoad n (by omega) := by
  have h := recurrence k hr hp hp' hLoad n hn
  rw [Finset.sum_add_distrib,
    ← ButterflyPopulationSums.address_sum (show 1 + (k + 1) ≤ k + 2 by omega) (fun _ => nodeBound rate p)] at h
  have hComp : (∑ _fixed : Component (k + 2) 1 (k + 1), mean k hr hp hp' hLoad n hn) =
      ∑ _fixed : Component (k + 2) 0 (k + 1), mean k hr hp hp' hLoad n hn := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
      component_card (show 1 + (k + 1) ≤ k + 2 by omega),
      component_card (show 0 + (k + 1) ≤ k + 2 by omega)]
  rw [hComp, ← StationaryBlockMeans.dimension_reduction (k + 1) k
    (show 0 + (k + 1) ≤ k + 2 by omega) hr hp hp' hLoad n hn] at h
  exact h

theorem mean_zero (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : mean k hr hp hp' hLoad 0 (by omega) = 0 := by
  simp [mean, occupation, population]

theorem mean_le_stages (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 2) :
    mean (k + 1) hr hp hp' hLoad n hn ≤ (n : ENNReal) * (∑ _v : Address (k + 2), nodeBound rate p) := by
  induction n with
  | zero => rw [mean_zero]; simp
  | succ n ih =>
    calc
      _ ≤ (∑ _v : Address (k + 2), nodeBound rate p) + mean (k + 1) hr hp hp' hLoad n (by omega) :=
        same_dimension_recurrence k hr hp hp' hLoad n (by omega)
      _ ≤ (∑ _v : Address (k + 2), nodeBound rate p) +
          (n : ENNReal) * (∑ _v : Address (k + 2), nodeBound rate p) := add_le_add le_rfl (ih (by omega))
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem mean_ne_top (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 2) :
    mean (k + 1) hr hp hp' hLoad n hn ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
    (ENNReal.sum_ne_top.mpr (fun _ _ => nodeBound_ne_top rate p))) (mean_le_stages k hr hp hp' hLoad n hn)

def level {d : ℕ} (j : Fin d) (state : Cube d) : ENNReal :=
  ∑ v : Address d, (FifoPopulationAccounting.countOfWork (state j v false) +
    FifoPopulationAccounting.countOfWork (state j v true))

theorem measurable_level {d : ℕ} (j : Fin d) : Measurable (level j) := by
  have hEval (v : Address d) (port : Bool) : Measurable
      (fun state : Cube d => FifoPopulationAccounting.countOfWork (state j v port)) :=
    FifoPopulationAccounting.measurable_countOfWork.comp
      ((measurable_pi_apply port).comp ((measurable_pi_apply v).comp (measurable_pi_apply j)))
  exact Finset.measurable_sum _ (fun v _ => (hEval v false).add (hEval v true))

def levelMean (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) : ENNReal :=
  ∫⁻ sample, level j (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
    ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure

theorem population_succ {d : ℕ} (state : Cube d) (n : ℕ) (hn : n + 1 ≤ d) :
    population (n + 1) hn state = population n (by omega) state + level ⟨n, by omega⟩ state := by
  unfold population
  rw [Fin.sum_univ_castSucc]
  rfl

theorem mean_succ (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n + 1 ≤ k + 1) :
    mean k hr hp hp' hLoad (n + 1) hn = mean k hr hp hp' hLoad n (by omega) +
      levelMean k hr hp hp' hLoad ⟨n, by omega⟩ := by
  unfold mean levelMean
  calc
    _ = ∫⁻ sample, occupation k hr hp hp' hLoad n (by omega) sample +
      level ⟨n, by omega⟩ (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
      ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure := by
        apply lintegral_congr
        intro sample
        exact population_succ _ n hn
    _ = _ := lintegral_add_left (measurable_occupation k hr hp hp' hLoad n (by omega)) _

/-- Every service level has stationary total population at most its
number of switches times the paper's auxiliary per-switch bound. -/
theorem level_mean_le (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 2)) :
    levelMean (k + 1) hr hp hp' hLoad j ≤ ∑ _v : Address (k + 2), nodeBound rate p := by
  have h := same_dimension_recurrence k hr hp hp' hLoad j.val (by omega)
  rw [mean_succ] at h
  apply ENNReal.le_of_add_le_add_left (mean_ne_top k hr hp hp' hLoad j.val (by omega))
  exact h.trans_eq (add_comm _ _)
end ButterflyQueues.StationaryLevelMeans
