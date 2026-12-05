module
public import ButterflyQueues.LCFSFirstExpectation
public import ButterflyQueues.LCFSPhysicalTailLimits
public import ButterflyQueues.FifoPopulationMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.ConvertedPopulationObservations
open Butterfly ButterflyDecomposition TailCoupling ClippedPopulation PoissonFifoLimits
variable {d : ℕ}

theorem clip_sum {I : Type*} (cap : NNReal) (s : Finset I) (f : I → ENNReal) :
    clip cap (∑ i ∈ s, f i) ≤ ∑ i ∈ s, clip cap (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [clip]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (clip_add cap _ _).trans (add_le_add le_rfl ih)

theorem first_clip_le (stage : Fin d) (fixed : Component d 1 (d - 1)) (cap : NNReal) (t : ℝ)
    (pair : LCFSRoutedLayer.Sample (Address d) × (Fin (d - 1) → Marks (d - 1))) :
    clip cap (LCFSFirstPrefixConversion.firstLCFS
      (LCFSFirstPrefixConversion.componentLeft stage fixed pair.1)
      (LCFSFirstPrefixConversion.componentRight stage fixed pair.1) t) ≤
        LCFSFirstExpectation.firstClips stage fixed cap t pair := by
  apply (clip_sum cap Finset.univ _).trans
  apply Finset.sum_le_sum
  intro v hv
  exact clip_add cap _ _

def tail (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (t : ℝ) (n : ℕ) (hn : n ≤ d - 1)
    (pair : LCFSRoutedLayer.Sample (Address d) × (Fin (d - 1) → Marks (d - 1))) : ENNReal :=
  FifoPrefixAccounting.prefixPopulation ((LCFSBoundaryCoupling.componentInputs stage fixed rate p pair.1).1)
    pair.2 t n hn

theorem measurable_tail (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (t : ℝ) (n : ℕ) (hn : n ≤ d - 1) : Measurable (tail stage fixed rate p t n hn) :=
  (FifoPopulationMeasurability.prefix_population t n hn).comp
    (((measurable_fst.comp (LCFSBoundaryRouting.measurable_external stage fixed rate p)).comp
      measurable_fst).prodMk measurable_snd)

theorem first_integrable (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (cap : NNReal) (t : ℝ) :
    Integrable (LCFSFirstExpectation.firstClips stage fixed cap t)
      ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  have hI (v : Address (d - 1)) (port : Bool) : Integrable
      (fun pair => clip cap (LCFSFinitePopulation.population (LCFSFirstExpectation.input stage fixed port pair v) 1 t))
      ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) :=
    clip_integrable _ cap ((LCFSFinitePopulation.measurable_population 1 t).comp
      (LCFSFirstExpectation.input_preserving stage fixed hr p v port).measurable)
  exact integrable_finsetSum _ (fun v _ => (hI v false).add (hI v true))

def observation (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (cap : NNReal) (t : ℝ) (n : ℕ) (hn : n ≤ d - 1)
    (pair : LCFSRoutedLayer.Sample (Address d) × (Fin (d - 1) → Marks (d - 1))) : ℝ :=
  LCFSFirstExpectation.firstClips stage fixed cap t pair + clip cap (tail stage fixed rate p t n hn pair)

theorem observation_integrable (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (cap : NNReal) (t : ℝ) (n : ℕ) (hn : n ≤ d - 1) :
    Integrable (observation stage fixed rate p cap t n hn)
      ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  exact (first_integrable stage fixed hr p cap t).add
    (clip_integrable _ cap (measurable_tail stage fixed rate p t n hn))

theorem observation_limit (k : ℕ) (stage : Fin (k + 2)) (fixed : Component (k + 2) 1 (k + 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (n : ℕ) (hn : n ≤ k + 1) :
    Tendsto (fun j : ℕ => ∫ pair, observation stage fixed rate p cap (j : ℝ) n hn pair
      ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 ((∑ _v : Address (k + 1),
        (LCFSFirstExpectation.portMean rate p false cap + LCFSFirstExpectation.portMean rate p true cap)) +
        ∫ sample, clip cap (population n hn
          (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
          ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address (k + 2)) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  have h := (LCFSFirstExpectation.first_limit stage fixed hr p hp hp' hLoad cap).add
    (LCFSPhysicalTailLimits.prefix_limit k stage fixed hr p hp hp' hLoad n hn cap)
  have hEq (j : ℕ) :
      (∫ pair, observation stage fixed rate p cap (j : ℝ) n hn pair
        ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) =
      (∫ pair, LCFSFirstExpectation.firstClips stage fixed cap (j : ℝ) pair
        ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) +
      ∫ pair, clip cap (tail stage fixed rate p (j : ℝ) n hn pair)
        ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p)) :=
    integral_add (first_integrable stage fixed hr p cap (j : ℝ))
      (clip_integrable _ cap (measurable_tail stage fixed rate p (j : ℝ) n hn))
  change Tendsto (fun j : ℕ =>
    (∫ pair, LCFSFirstExpectation.firstClips stage fixed cap (j : ℝ) pair
      ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) +
    ∫ pair, clip cap (tail stage fixed rate p (j : ℝ) n hn pair)
      ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) atTop _ at h
  simp only [← hEq] at h
  exact h
end ButterflyQueues.ConvertedPopulationObservations
