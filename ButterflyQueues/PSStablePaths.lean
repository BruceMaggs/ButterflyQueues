module
public import ButterflyQueues.PSPopulationMean
public import ButterflyQueues.PSReverseInput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSStablePaths
abbrev Sample := Measure (ℝ × ℝ)
def law (rate : NNReal) : Measure Sample := if rate = 0 then Measure.dirac 0 else PSCycles.pathLaw rate

theorem law_probability (rate : NNReal) (hRate : (rate : ℝ) < 1) : IsProbabilityMeasure (law rate) := by
  classical
  by_cases hz : rate = 0
  · subst rate; simp only [law, ite_true]; infer_instance
  · simpa only [law, ite_eq_right hz] using PSCycles.pathLaw_probability (pos_iff_ne_zero.mpr hz) hRate

theorem input_preserving (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving LCFSCycles.arrivalProcess (law rate) (EquilibriumExponential.sourceLaw rate) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    refine ⟨LCFSCycles.measurable_arrivalProcess, ?_⟩
    simp [law, EquilibriumExponential.sourceLaw, Measure.map_dirac' LCFSCycles.measurable_arrivalProcess, LCFSCycles.arrivalProcess]
  · simpa only [law, ite_eq_right hz] using PSCycleInput.arrivals_law (pos_iff_ne_zero.mpr hz) hRate

theorem output_preserving (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving LCFSCycles.departureProcess (law rate) (EquilibriumExponential.sourceLaw rate) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    refine ⟨LCFSCycles.measurable_departureProcess, ?_⟩
    simp [law, EquilibriumExponential.sourceLaw, Measure.map_dirac' LCFSCycles.measurable_departureProcess, LCFSCycles.departureProcess]
  · simpa only [law, ite_eq_right hz] using PSReverseInput.departures_law (pos_iff_ne_zero.mpr hz) hRate

def population (rate : NNReal) (p : Sample) : ENNReal :=
  if rate = 0 then 0 else ((PSJointQueue.pathState 0 p).length : ENNReal)

theorem measurable_population (rate : NNReal) : Measurable (population rate) := by
  classical
  unfold population
  by_cases hz : rate = 0
  · simp only [if_pos hz]; exact measurable_const
  · simp only [if_neg hz]
    exact (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      (FiniteListSpace.measurable_length.comp (PSJointQueue.measurable_pathState 0))

theorem population_mean (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    (∫⁻ p, population rate p ∂law rate) = ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  classical
  by_cases hz : rate = 0
  · subst rate; simp [population]
  · simpa only [population, law, ite_eq_right hz] using
      PSPopulationMean.population_lintegral (pos_iff_ne_zero.mpr hz) hRate
end ButterflyQueues.PSStablePaths