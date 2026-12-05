module
public import ButterflyQueues.LCFSFiniteExpectation
public import ButterflyQueues.LCFSFirstPrefixConversion
public import ButterflyQueues.FifoPopulationMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PoissonFifoPopulationComparison
open ClippedPopulation

/-- The empty-start physical FIFO population is bounded by the physical
LCFS population on the same single positive stable Poisson input. -/
theorem ae_population_le {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ t : ℝ,
      FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) t ≤
        LCFSFinitePopulation.population μ 1 t := by
  filter_upwards [LCFSFirstPrefixConversion.ae_good hr hLoad] with μ hμ
  intro t
  apply FifoPrefixAccounting.le_of_balances
    (FifoPopulationAccounting.conservation (LCFSFinitePopulation.arrival μ 1) t)
    (LCFSFinitePopulation.conservation μ hμ.1 hμ.2.1 1 t)
    ((NatMergePoints.left_count_finite (LCFSFirstPrefixConversion.arrival_mono μ)
      (LCFSFirstPrefixConversion.arrival_future μ hμ) t).ne)
  exact PacketCountAccounting.counts_antitone hμ.2.2 t

theorem clipped_integral_le {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1)
    (cap : NNReal) (t : ℝ) :
    (∫ μ, clip cap (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) t)
      ∂EquilibriumExponential.sourceLaw rate) ≤
    ∫ μ, clip cap (LCFSFinitePopulation.population μ 1 t) ∂EquilibriumExponential.sourceLaw rate := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hM : Measurable (fun μ => FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) t) :=
    FifoPopulationMeasurability.queue _ (LCFSFinitePopulation.measurable_arrival 1) t
  exact integral_mono_ae (clip_integrable _ cap hM)
    (clip_integrable _ cap (LCFSFinitePopulation.measurable_population 1 t))
    ((ae_population_le hr hLoad).mono (fun _ h => clip_mono cap (h t)))
end ButterflyQueues.PoissonFifoPopulationComparison
