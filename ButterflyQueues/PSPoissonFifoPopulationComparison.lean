module
public import ButterflyQueues.PSFirstExpectation
public import ButterflyQueues.FifoPSFutureComparison
public import ButterflyQueues.FifoPopulationMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PSPoissonFifoPopulationComparison
open ClippedPopulation

/-- Empty-start FIFO population is bounded in mean by the actual
stationary PS queue at every time, including the routing boundary cases. -/
theorem clipped_integral_le {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1)
    (cap : NNReal) (time : ℝ) :
    (∫ μ, clip cap (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) time)
      ∂EquilibriumExponential.sourceLaw rate) ≤
      ∫ path, clip cap (PSFirstExpectation.count 0 path) ∂PSCycles.pathLaw rate := by
  have := PSCycles.pathLaw_probability hr hLoad
  have hM : Measurable (fun μ => FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) time) :=
    FifoPopulationMeasurability.queue _ (LCFSFinitePopulation.measurable_arrival 1) time
  have hInput := PSCycleInput.arrivals_law hr hLoad
  have hInt := hInput.hasLaw.integral_comp (((measurable_clip cap).comp hM).aestronglyMeasurable)
  have hPopulation := hInput.quasiMeasurePreserving.ae (FifoPSFutureComparison.source_population_le hr hLoad)
  calc
    _ = ∫ path, clip cap (FifoPopulationAccounting.population
        (LCFSFinitePopulation.arrival (LCFSCycles.arrivalProcess path) 1) time) ∂PSCycles.pathLaw rate := hInt.symm
    _ ≤ ∫ path, clip cap (PSFirstExpectation.count time path) ∂PSCycles.pathLaw rate := by
      apply integral_mono_ae (clip_integrable _ cap (hM.comp LCFSCycles.measurable_arrivalProcess))
        (clip_integrable _ cap (PSFirstExpectation.measurable_count time))
      filter_upwards [hPopulation] with path hp
      dsimp only [Function.comp_def]
      rw [PSFirstPrefixConversion.arrival_eq]
      exact clip_mono cap (hp time)
    _ = _ := ((PSFirstExpectation.count_identDistrib hr hLoad time).comp (measurable_clip cap)).integral_eq
end ButterflyQueues.PSPoissonFifoPopulationComparison
