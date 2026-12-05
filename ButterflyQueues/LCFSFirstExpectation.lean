module
public import ButterflyQueues.LCFSFiniteExpectation
public import ButterflyQueues.LCFSFirstPrefixConversion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.LCFSFirstExpectation
open Butterfly ButterflyDecomposition ClippedPopulation RoutedPoissonSourceLaw
variable {d : ℕ}

def input (stage : Fin d) (fixed : Component d 1 (d - 1)) (port : Bool)
    (pair : LCFSRoutedLayer.Sample (Address d) × (Fin (d - 1) → TailCoupling.Marks (d - 1)))
    (v : Address (d - 1)) : Measure ℝ :=
  if port then LCFSFirstPrefixConversion.componentRight stage fixed pair.1 v
  else LCFSFirstPrefixConversion.componentLeft stage fixed pair.1 v

theorem input_preserving (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (v : Address (d - 1)) (port : Bool) :
    MeasurePreserving (fun pair => input stage fixed port pair v)
      ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p))
      (EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have hEval (w : Address d) : MeasurePreserving
      (fun pair : LCFSRoutedLayer.Sample (Address d) × (Fin (d - 1) → TailCoupling.Marks (d - 1)) => pair.1 w)
      ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p))
      (FirstLevelDepartureStreams.samplingLaw rate p) :=
    (measurePreserving_eval_infinitePi _ w).comp measurePreserving_fst
  cases port
  · exact (RoutedPoissonSourceLaw.input_preserving hr p false).comp (hEval (assemble fixed v))
  · exact (RoutedPoissonSourceLaw.input_preserving hr p true).comp (hEval (flipBit stage (assemble fixed v)))

def portMean (rate : NNReal) (p : unitInterval) (port : Bool) (cap : NNReal) : ℝ :=
  ∫ μ, clip cap (LCFSFiniteExpectation.count 0 (LCFSOnPoissonSource.realize μ))
    ∂EquilibriumExponential.sourceLaw (portRate rate p port)

def firstClips (stage : Fin d) (fixed : Component d 1 (d - 1)) (cap : NNReal) (t : ℝ)
    (pair : LCFSRoutedLayer.Sample (Address d) × (Fin (d - 1) → TailCoupling.Marks (d - 1))) : ℝ :=
  ∑ v : Address (d - 1),
    (clip cap (LCFSFinitePopulation.population (input stage fixed false pair v) 1 t) +
      clip cap (LCFSFinitePopulation.population (input stage fixed true pair v) 1 t))

/-- The sum of bounded first-port observations has its exact stationary
mean limit under the original full source/routing law. -/
theorem first_limit (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (cap : NNReal) :
    Tendsto (fun n : ℕ => ∫ pair, firstClips stage fixed cap (n : ℝ) pair
      ∂((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p))) atTop
      (𝓝 (∑ _v : Address (d - 1), (portMean rate p false cap + portMean rate p true cap))) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  let P := (LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)
  have hM (n : ℕ) (v : Address (d - 1)) (port : Bool) : Measurable
      (fun pair => LCFSFinitePopulation.population (input stage fixed port pair v) 1 (n : ℝ)) :=
    (LCFSFinitePopulation.measurable_population 1 (n : ℝ)).comp (input_preserving stage fixed hr p v port).measurable
  have hI (n : ℕ) (v : Address (d - 1)) (port : Bool) : Integrable
      (fun pair => clip cap (LCFSFinitePopulation.population (input stage fixed port pair v) 1 (n : ℝ))) P :=
    clip_integrable P cap (hM n v port)
  have hLim (v : Address (d - 1)) (port : Bool) :=
    LCFSFiniteExpectation.clip_limit_on_input (LCFSMergedTails.port_rate_pos hr p hp hp' port)
      (LCFSRoutedSwitch.port_load rate p hLoad port) (input_preserving stage fixed hr p v port) cap
  have hSum := tendsto_finsetSum Finset.univ (fun v _ => (hLim v false).add (hLim v true))
  have hIntegral (n : ℕ) : (∫ pair, firstClips stage fixed cap (n : ℝ) pair ∂P) =
      ∑ v : Address (d - 1),
        ((∫ pair, clip cap (LCFSFinitePopulation.population (input stage fixed false pair v) 1 (n : ℝ)) ∂P) +
          ∫ pair, clip cap (LCFSFinitePopulation.population (input stage fixed true pair v) 1 (n : ℝ)) ∂P) := by
    unfold firstClips
    have hiSum (v : Address (d - 1)) : Integrable (fun pair =>
        clip cap (LCFSFinitePopulation.population (input stage fixed false pair v) 1 (n : ℝ)) +
          clip cap (LCFSFinitePopulation.population (input stage fixed true pair v) 1 (n : ℝ))) P :=
      (hI n v false).add (hI n v true)
    rw [integral_finsetSum Finset.univ (fun v _ => hiSum v)]
    apply Finset.sum_congr rfl
    intro v hv
    exact integral_add (hI n v false) (hI n v true)
  change Tendsto (fun n : ℕ => ∑ v : Address (d - 1),
    ((∫ pair, clip cap (LCFSFinitePopulation.population (input stage fixed false pair v) 1 (n : ℝ)) ∂P) +
      ∫ pair, clip cap (LCFSFinitePopulation.population (input stage fixed true pair v) 1 (n : ℝ)) ∂P))
    atTop (𝓝 (∑ _v : Address (d - 1), (portMean rate p false cap + portMean rate p true cap))) at hSum
  simp only [← hIntegral] at hSum
  exact hSum

theorem port_mean_nonneg (rate : NNReal) (p : unitInterval) (port : Bool) (cap : NNReal) :
    0 ≤ portMean rate p port cap := integral_nonneg (fun _ => clip_nonneg cap _)

theorem first_mean_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (cap : NNReal) :
    ENNReal.ofReal (∑ _v : Address k, (portMean rate p false cap + portMean rate p true cap)) ≤
      ∑ _v : Address k,
        (ENNReal.ofReal ((portRate rate p false : ℝ) / (1 - (portRate rate p false : ℝ))) +
          ENNReal.ofReal ((portRate rate p true : ℝ) / (1 - (portRate rate p true : ℝ)))) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg
    (port_mean_nonneg rate p false cap) (port_mean_nonneg rate p true cap))]
  apply Finset.sum_le_sum
  intro v hv
  rw [ENNReal.ofReal_add (port_mean_nonneg rate p false cap) (port_mean_nonneg rate p true cap)]
  exact add_le_add
    (LCFSFiniteExpectation.clip_mean_bound (LCFSMergedTails.port_rate_pos hr p hp hp' false)
      (LCFSRoutedSwitch.port_load rate p hLoad false) cap)
    (LCFSFiniteExpectation.clip_mean_bound (LCFSMergedTails.port_rate_pos hr p hp hp' true)
      (LCFSRoutedSwitch.port_load rate p hLoad true) cap)
end ButterflyQueues.LCFSFirstExpectation
