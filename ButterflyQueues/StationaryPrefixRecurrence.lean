module
public import ButterflyQueues.GlobalPopulationObservations
public import ButterflyQueues.ClippedComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.StationaryPrefixRecurrence
open Butterfly ButterflyDecomposition ClippedPopulation PoissonFifoLimits RoutedPoissonSourceLaw
variable {rate : NNReal} {p : unitInterval}

def occupation (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 1)
    (sample : (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.Sample) : ENNReal :=
  population n hn (view ((NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.state 0 sample))

theorem measurable_occupation (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 1) :
    Measurable (occupation k hr hp hp' hLoad n hn) :=
  (measurable_population n hn).comp (measurable_view.comp
    (JointStationaryNetwork.measurable_state (NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference 0))

def mean (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 1) : ENNReal :=
  ∫⁻ sample, occupation k hr hp hp' hLoad n hn sample
    ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure

def nodeBound (rate : NNReal) (p : unitInterval) : ENNReal :=
  ENNReal.ofReal ((portRate rate p false : ℝ) / (1 - (portRate rate p false : ℝ))) +
    ENNReal.ofReal ((portRate rate p true : ℝ) / (1 - (portRate rate p true : ℝ)))

theorem nodeBound_ne_top (rate : NNReal) (p : unitInterval) : nodeBound rate p ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

theorem nodeBound_eq_paper (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    nodeBound rate p = ENNReal.ofReal
      (((rate : ℝ) * (p : ℝ)) / (1 - (rate : ℝ) * (p : ℝ)) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  have hQ : 0 ≤ (portRate rate p false : ℝ) / (1 - (portRate rate p false : ℝ)) :=
    div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr (LCFSRoutedSwitch.port_load rate p hLoad false)).le
  have hP : 0 ≤ (portRate rate p true : ℝ) / (1 - (portRate rate p true : ℝ)) :=
    div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr (LCFSRoutedSwitch.port_load rate p hLoad true)).le
  rw [nodeBound, ← ENNReal.ofReal_add hQ hP]
  congr 1
  simp only [portRate, PoissonColourCounts.routing_rate, QueueInput.portProbability,
    Bool.false_eq_true, ite_false, ite_true]
  exact add_comm _ _

/-- Concrete stationary prefix population recurrence. Every comparison,
joint input/routing law and limiting argument is proved for this network;
no finite-mean or recurrence premise is assumed. -/
theorem recurrence (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ k + 1) :
    mean (k + 1) hr hp hp' hLoad (n + 1) (by omega) ≤
      ∑ _fixed : Component (k + 2) 1 (k + 1),
        ((∑ _v : Address (k + 1), nodeBound rate p) + mean k hr hp hp' hLoad n hn) := by
  unfold mean
  apply mean_le_of_clips _ (measurable_occupation (k + 1) hr hp hp' hLoad (n + 1) (by omega))
  intro cap
  let rootCap : ℝ := ∑ _v : Address (k + 1),
    (LCFSFirstExpectation.portMean rate p false cap + LCFSFirstExpectation.portMean rate p true cap)
  let smallCap : ℝ := ∫ sample, clip cap (occupation k hr hp hp' hLoad n hn sample)
    ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure
  have hRootPos : 0 ≤ rootCap := Finset.sum_nonneg (fun _ _ => add_nonneg
    (LCFSFirstExpectation.port_mean_nonneg rate p false cap) (LCFSFirstExpectation.port_mean_nonneg rate p true cap))
  have hSmallPos : 0 ≤ smallCap := integral_nonneg (fun _ => clip_nonneg cap _)
  have hClip : (∫ sample, clip cap (occupation (k + 1) hr hp hp' hLoad (n + 1) (by omega) sample)
      ∂(NativeFifoHistory.model hr hp hp' hLoad (k + 1) (by omega)).reference.base.measure) ≤
        ∑ _fixed : Component (k + 2) 1 (k + 1), (rootCap + smallCap) :=
    GlobalPopulationObservations.stationary_clipped_le k hr p hp hp' hLoad cap n hn
  calc
    _ ≤ ENNReal.ofReal (∑ _fixed : Component (k + 2) 1 (k + 1), (rootCap + smallCap)) :=
      ENNReal.ofReal_le_ofReal hClip
    _ = ∑ _fixed : Component (k + 2) 1 (k + 1),
        (ENNReal.ofReal rootCap + ENNReal.ofReal smallCap) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg hRootPos hSmallPos)]
      simp only [ENNReal.ofReal_add hRootPos hSmallPos]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro fixed hf
      apply add_le_add
      · exact LCFSFirstExpectation.first_mean_bound (k + 1) hr p hp hp' hLoad cap
      · exact ClippedComparison.clip_mean_le_mean _ cap (measurable_occupation k hr hp hp' hLoad n hn)
end ButterflyQueues.StationaryPrefixRecurrence
