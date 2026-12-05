module
public import ButterflyQueues.GlobalFirstConversion
public import ButterflyQueues.OriginalFifoPopulationLimits
public import ButterflyQueues.ConvertedPopulationObservations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.GlobalPopulationObservations
open Butterfly ButterflyDecomposition TailCoupling FirstLevelSourceLaw ClippedPopulation PoissonFifoLimits
open ConvertedPopulationObservations

abbrev Sample (k : ℕ) := (Address (k + 2) → BilateralRenewal.Gaps × ℝ) × (Fin (k + 2) → Marks (k + 2))
def law (k : ℕ) (rate : NNReal) (p : unitInterval) : Measure (Sample k) :=
  (Measure.infinitePi (fun _ : Address (k + 2) => PoissonOriginCalibration.samplingLaw rate)).prod
    (RatedButterfly.routingLaw (k + 2) p)

theorem law_probability (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (law k rate p) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  unfold law
  infer_instance

def component (k : ℕ) (fixed : Component (k + 2) 1 (k + 1)) (pair : Sample k) :=
  ((sourceTail (k + 1) pair).1, componentRouting (k + 1) fixed (sourceTail (k + 1) pair).2)

def x (k : ℕ) (t : ℝ) (n : ℕ) (hn : n ≤ k + 1) (pair : Sample k) : ENNReal :=
  FifoPrefixAccounting.prefixPopulation (StationaryCouplingBase.external pair.1)
    (positiveRouting (k + 2) pair.2) t (n + 1) (by omega)

def y (k : ℕ) (rate : NNReal) (p : unitInterval) (cap : NNReal)
    (t : ℝ) (n : ℕ) (hn : n ≤ k + 1) (pair : Sample k) : ℝ :=
  ∑ fixed : Component (k + 2) 1 (k + 1),
    observation 0 fixed rate p cap t n hn (component k fixed pair)

theorem measurable_x (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (t : ℝ) (n : ℕ) (hn : n ≤ k + 1) : Measurable (x k t n hn) :=
  (FifoPopulationMeasurability.prefix_population t (n + 1) (by omega)).comp
    (ordinary_preserving (k + 2) hr p).measurable

theorem integrable_y (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (cap : NNReal)
    (t : ℝ) (n : ℕ) (hn : n ≤ k + 1) : Integrable (y k rate p cap t n hn) (law k rate p) := by
  have hI (fixed : Component (k + 2) 1 (k + 1)) : Integrable
      (fun pair => observation 0 fixed rate p cap t n hn (component k fixed pair)) (law k rate p) :=
    (component_preserving (k + 1) fixed hr p).hasLaw.integrable_comp
      (observation_integrable 0 fixed hr p cap t n hn)
  exact integrable_finsetSum _ (fun fixed _ => hI fixed)

theorem ae_clip_comparison (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (t : ℝ) (n : ℕ) (hn : n ≤ k + 1) :
    ∀ᵐ pair ∂law k rate p, clip cap (x k t n hn pair) ≤ y k rate p cap t n hn pair := by
  filter_upwards [GlobalFirstConversion.ae_prefix_comparison (k + 1) hr p hp hp' hLoad] with pair hPair
  apply (clip_mono cap (hPair t n hn)).trans
  apply (clip_sum cap Finset.univ _).trans
  apply Finset.sum_le_sum
  intro fixed hf
  exact (clip_add cap _ _).trans
    (add_le_add (first_clip_le 0 fixed cap t (component k fixed pair)) le_rfl)

theorem integral_comparison (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (t : ℝ) (n : ℕ) (hn : n ≤ k + 1) :
    (∫ pair, clip cap (x k t n hn pair) ∂law k rate p) ≤ ∫ pair, y k rate p cap t n hn pair ∂law k rate p := by
  have := law_probability k hr p
  exact integral_mono_ae (clip_integrable _ cap (measurable_x k hr p t n hn))
    (integrable_y k hr p cap t n hn) (ae_clip_comparison k hr p hp hp' hLoad cap t n hn)

theorem y_limit (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (n : ℕ) (hn : n ≤ k + 1) :
    Tendsto (fun j : ℕ => ∫ pair, y k rate p cap (j : ℝ) n hn pair ∂law k rate p) atTop
      (𝓝 (∑ _fixed : Component (k + 2) 1 (k + 1),
        ((∑ _v : Address (k + 1),
          (LCFSFirstExpectation.portMean rate p false cap + LCFSFirstExpectation.portMean rate p true cap)) +
          ∫ sample, clip cap (population n hn
            (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
            ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure))) := by
  have hComp (fixed : Component (k + 2) 1 (k + 1)) := observation_limit k 0 fixed hr p hp hp' hLoad cap n hn
  have hIntegral (fixed : Component (k + 2) 1 (k + 1)) (j : ℕ) :=
    (component_preserving (k + 1) fixed hr p).hasLaw.integral_comp
      (observation_integrable 0 fixed hr p cap (j : ℝ) n hn).aestronglyMeasurable
  have hCompLimit (fixed : Component (k + 2) 1 (k + 1)) :
      Tendsto (fun j : ℕ => ∫ pair, observation 0 fixed rate p cap (j : ℝ) n hn (component k fixed pair) ∂law k rate p)
        atTop (𝓝 ((∑ _v : Address (k + 1),
          (LCFSFirstExpectation.portMean rate p false cap + LCFSFirstExpectation.portMean rate p true cap)) +
          ∫ sample, clip cap (population n hn
            (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
            ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
    convert hComp fixed using 1
    funext j
    simpa only [show k + 2 - 1 = k + 1 by omega, Function.comp_def, component, law] using hIntegral fixed j
  have h := tendsto_finsetSum Finset.univ (fun fixed _ => hCompLimit fixed)
  have hSum (j : ℕ) : (∫ pair, y k rate p cap (j : ℝ) n hn pair ∂law k rate p) =
      ∑ fixed : Component (k + 2) 1 (k + 1),
        ∫ pair, observation 0 fixed rate p cap (j : ℝ) n hn (component k fixed pair) ∂law k rate p :=
    integral_finsetSum _ (fun fixed _ => (component_preserving (k + 1) fixed hr p).hasLaw.integrable_comp
      (observation_integrable 0 fixed hr p cap (j : ℝ) n hn))
  simp only [← hSum] at h
  exact h

/-- The concrete stationary prefix comparison with bounded counts.
All path orders, source laws and expectation limits are instantiated. -/
theorem stationary_clipped_le (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (n : ℕ) (hn : n ≤ k + 1) :
    (∫ sample, clip cap (population (n + 1) (show n + 1 ≤ k + 2 by omega)
      (view ((NativeFifoHistory.model (d := k + 2) hr hp hp' hLoad (k + 1) (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad (k + 1) (by omega)).reference.base.measure) ≤
      ∑ _fixed : Component (k + 2) 1 (k + 1),
        ((∑ _v : Address (k + 1),
          (LCFSFirstExpectation.portMean rate p false cap + LCFSFirstExpectation.portMean rate p true cap)) +
          ∫ sample, clip cap (population n hn
            (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
            ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure) :=
  le_of_tendsto_of_tendsto'
    (OriginalFifoPopulationLimits.prefix_limit (k + 1) hr p hp hp' hLoad (n + 1) (by omega) cap)
    (y_limit k hr p hp hp' hLoad cap n hn)
    (fun j => integral_comparison k hr p hp hp' hLoad cap (j : ℝ) n hn)
end ButterflyQueues.GlobalPopulationObservations
