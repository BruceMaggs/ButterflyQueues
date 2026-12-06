module
public import ButterflyQueues.PSStablePaths
set_option linter.style.header false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

namespace ButterflyQueues.InstantaneousPaths

/-! Zero service is represented by the actual marked path `(arrival, arrival)`.
There is no load restriction: this queue has zero population at every time. -/

def path (events : Measure ℝ) : Measure (ℝ × ℝ) :=
  events.map (fun t => (t, t))

theorem measurable_path : Measurable path :=
  Measure.measurable_map _ (measurable_id.prodMk measurable_id)

@[simp] theorem arrivals_path (events : Measure ℝ) :
    LCFSCycles.arrivalProcess (path events) = events := by
  unfold LCFSCycles.arrivalProcess path
  rw [Measure.map_map measurable_fst (show Measurable (fun t : ℝ => (t, t)) from
    measurable_id.prodMk measurable_id)]
  exact Measure.map_id

@[simp] theorem departures_path (events : Measure ℝ) :
    LCFSCycles.departureProcess (path events) = events := by
  unfold LCFSCycles.departureProcess path
  rw [Measure.map_map measurable_snd (show Measurable (fun t : ℝ => (t, t)) from
    measurable_id.prodMk measurable_id)]
  exact Measure.map_id

def law (rate : NNReal) : Measure PSStablePaths.Sample :=
  (EquilibriumExponential.sourceLaw rate).map path

theorem law_probability (rate : NNReal) : IsProbabilityMeasure (law rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  unfold law
  exact (Measure.isProbabilityMeasure_map_iff measurable_path.aemeasurable).2 inferInstance

theorem input_preserving (rate : NNReal) :
    MeasurePreserving LCFSCycles.arrivalProcess (law rate)
      (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨LCFSCycles.measurable_arrivalProcess, ?_⟩
  rw [law, Measure.map_map LCFSCycles.measurable_arrivalProcess measurable_path]
  rw [show LCFSCycles.arrivalProcess ∘ path = id from funext arrivals_path]
  exact Measure.map_id

theorem output_preserving (rate : NNReal) :
    MeasurePreserving LCFSCycles.departureProcess (law rate)
      (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨LCFSCycles.measurable_departureProcess, ?_⟩
  rw [law, Measure.map_map LCFSCycles.measurable_departureProcess measurable_path]
  rw [show LCFSCycles.departureProcess ∘ path = id from funext departures_path]
  exact Measure.map_id

/-- Half-open occupancy convention: a packet is present from its arrival
through, but excluding, its departure. Instantaneous jobs occupy no time. -/
def population (t : ℝ) (events : Measure ℝ) : ENNReal :=
  events {s | s ≤ t ∧ t < s}

@[simp] theorem population_eq_zero (t : ℝ) (events : Measure ℝ) :
    population t events = 0 := by
  have h : {s : ℝ | s ≤ t ∧ t < s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hs => not_lt_of_ge hs
  rw [population, h, measure_empty]

end ButterflyQueues.InstantaneousPaths
