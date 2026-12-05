module
public import ButterflyQueues.LCFSOnPoissonSource
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSStableSource

def empty : LCFSSourcePaths.JointObservation := (0, fun _ => [])

/-- The zero-rate queue is the genuine empty marked path and stack.
At positive rates the same supplied input drives the constructed LCFS queue. -/
def realize (rate : ℝ≥0) (μ : Measure ℝ) : LCFSSourcePaths.JointObservation := by
  classical
  exact if rate = 0 then empty else LCFSOnPoissonSource.realize μ

theorem realize_zero : realize 0 = (fun _ => empty) := by
  funext μ
  simp [realize]

theorem realize_pos {rate : ℝ≥0} (hz : rate ≠ 0) : realize rate = LCFSOnPoissonSource.realize := by
  funext μ
  simp [realize, hz]

def law (rate : ℝ≥0) : Measure LCFSSourcePaths.JointObservation := by
  classical
  exact if rate = 0 then Measure.dirac empty else LCFSSourcePaths.jointLaw rate

theorem measurable_realize (rate : ℝ≥0) : Measurable (realize rate) := by
  classical
  by_cases hz : rate = 0
  · subst rate; rw [realize_zero]; exact measurable_const
  · rw [realize_pos hz]; exact LCFSOnPoissonSource.measurable_realize

theorem preserving (rate : ℝ≥0) :
    MeasurePreserving (realize rate) (EquilibriumExponential.sourceLaw rate) (law rate) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    refine ⟨measurable_realize 0, ?_⟩
    simp [realize_zero, law, EquilibriumExponential.sourceLaw, Measure.map_dirac']
  · simpa only [realize_pos hz, law, ite_eq_right hz] using
      (LCFSOnPoissonSource.preserving (pos_iff_ne_zero.mpr hz))

theorem law_probability (rate : ℝ≥0) : IsProbabilityMeasure (law rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  rw [← (preserving rate).map_eq]
  infer_instance

theorem empty_arrivals : ConcreteLCFSNode.arrivals empty = 0 := by
  simp [ConcreteLCFSNode.arrivals, empty, LCFSCycles.arrivalProcess]
theorem empty_departures : ConcreteLCFSNode.departures empty = 0 := by
  simp [ConcreteLCFSNode.departures, empty, LCFSCycles.departureProcess]

theorem arrivals_eq (rate : ℝ≥0) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ConcreteLCFSNode.arrivals (realize rate μ) = μ := by
  classical
  by_cases hz : rate = 0
  · subst rate
    have hZero : ∀ᵐ μ ∂EquilibriumExponential.sourceLaw 0, μ Set.univ = 0 := by
      rw [EquilibriumExponential.sourceLaw, ite_eq_left rfl]
      exact (ae_dirac_iff (measurableSet_eq_fun
        (Measure.measurable_coe MeasurableSet.univ) measurable_const)).mpr (by simp)
    filter_upwards [hZero] with μ hμ
    rw [realize, ite_eq_left rfl, empty_arrivals, (Measure.measure_univ_eq_zero.mp hμ)]
  · simpa only [realize, ite_eq_right hz] using LCFSOnPoissonSource.arrivals_eq (pos_iff_ne_zero.mpr hz)

def output (rate : ℝ≥0) (μ : Measure ℝ) : Measure ℝ := ConcreteLCFSNode.departures (realize rate μ)

theorem output_zero : output 0 = (fun _ => 0) := by
  funext μ
  simp [output, realize, empty_departures]

theorem output_pos {rate : ℝ≥0} (hz : rate ≠ 0) : output rate = LCFSOnPoissonSource.output := by
  funext μ
  simp only [output, realize_pos hz, LCFSOnPoissonSource.output]

theorem measurable_output (rate : ℝ≥0) : Measurable (output rate) :=
  ConcreteLCFSNode.measurable_departures.comp (measurable_realize rate)

theorem output_preserving (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving (output rate) (EquilibriumExponential.sourceLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    refine ⟨measurable_output 0, ?_⟩
    simp [output_zero, EquilibriumExponential.sourceLaw, Measure.map_dirac']
  · simpa only [output_pos hz] using
      LCFSOnPoissonSource.output_preserving (pos_iff_ne_zero.mpr hz) hRate

def population (rate : ℝ≥0) (μ : Measure ℝ) : ℝ≥0∞ :=
  ((ConcreteLCFSNode.state 0 (realize rate μ)).length : ℝ≥0∞)

theorem measurable_population (rate : ℝ≥0) : Measurable (population rate) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    (FiniteListSpace.measurable_length.comp ((ConcreteLCFSNode.measurable_state 0).comp (measurable_realize rate)))

theorem population_mean (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    (∫⁻ μ, population rate μ ∂EquilibriumExponential.sourceLaw rate) =
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    simp [population, realize, empty, ConcreteLCFSNode.state]
  · simpa only [population, realize, ite_eq_right hz] using
      LCFSOnPoissonSource.population_mean (pos_iff_ne_zero.mpr hz) hRate
end ButterflyQueues.LCFSStableSource
