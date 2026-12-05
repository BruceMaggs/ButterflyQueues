module
public import ButterflyQueues.ClippedPopulation
public import ButterflyQueues.LCFSFinitePopulation
public import ButterflyQueues.BoundedCouplingExpectations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSFiniteExpectation
open ClippedPopulation

def count (t : ℝ) (observation : LCFSSourcePaths.JointObservation) : ENNReal :=
  ((ConcreteLCFSNode.state t observation).length : ENNReal)

theorem measurable_count (t : ℝ) : Measurable (count t) :=
  (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
    (FiniteListSpace.measurable_length.comp (ConcreteLCFSNode.measurable_state t))

theorem count_identDistrib {rate : NNReal} (hr : 0 < rate) (t : ℝ) :
    IdentDistrib (fun μ => count t (LCFSOnPoissonSource.realize μ))
      (fun μ => count 0 (LCFSOnPoissonSource.realize μ))
      (EquilibriumExponential.sourceLaw rate) (EquilibriumExponential.sourceLaw rate) := by
  have hId : IdentDistrib LCFSOnPoissonSource.realize id
      (EquilibriumExponential.sourceLaw rate) (LCFSSourcePaths.jointLaw rate) := by
    refine ⟨LCFSOnPoissonSource.measurable_realize.aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (LCFSOnPoissonSource.preserving hr).map_eq
  have hState := (ConcreteLCFSNode.stationary hr t).comp
    (((measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      FiniteListSpace.measurable_length).comp measurable_fst)
  have hCount : IdentDistrib (count t) (count 0) (LCFSSourcePaths.jointLaw rate)
      (LCFSSourcePaths.jointLaw rate) := hState
  exact ((hId.comp (measurable_count t)).trans hCount).trans (hId.comp (measurable_count 0)).symm

/-- Physical finite-start LCFS population has the correct bounded
stationary expectation limit on its supplied Poisson source. -/
theorem clip_limit {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1) (cap : NNReal) :
    Tendsto (fun n : ℕ => ∫ μ, clip cap (LCFSFinitePopulation.population μ 1 (n : ℝ))
      ∂EquilibriumExponential.sourceLaw rate) atTop
      (𝓝 (∫ μ, clip cap (count 0 (LCFSOnPoissonSource.realize μ))
        ∂EquilibriumExponential.sourceLaw rate)) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  apply BoundedCouplingExpectations.observation_tendsto (EquilibriumExponential.sourceLaw rate)
    (EquilibriumExponential.sourceLaw rate)
    (fun n μ => LCFSFinitePopulation.population μ 1 (n : ℝ))
    (fun n μ => count (n : ℝ) (LCFSOnPoissonSource.realize μ))
    (fun μ => count 0 (LCFSOnPoissonSource.realize μ))
    (fun n => LCFSFinitePopulation.measurable_population 1 (n : ℝ))
    (fun n => count_identDistrib hr (n : ℝ)) ?_
    (clip cap) (measurable_clip cap) cap (clip_bound cap)
  filter_upwards [LCFSFinitePopulation.ae_eventual_population hr hLoad] with μ hμ
  exact (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually (hμ 1)

theorem clip_mean_bound {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1) (cap : NNReal) :
    ENNReal.ofReal (∫ μ, clip cap (count 0 (LCFSOnPoissonSource.realize μ))
      ∂EquilibriumExponential.sourceLaw rate) ≤ ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  rw [← LCFSOnPoissonSource.population_mean hr hLoad]
  have hm : Measurable (fun μ => count 0 (LCFSOnPoissonSource.realize μ)) :=
    (measurable_count 0).comp LCFSOnPoissonSource.measurable_realize
  rw [clip_integral (EquilibriumExponential.sourceLaw rate) cap hm]
  exact lintegral_mono (fun _ => min_le_left _ _)

theorem clip_limit_on_input {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {input : Ω → Measure ℝ} {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1)
    (hInput : MeasurePreserving input P (EquilibriumExponential.sourceLaw rate)) (cap : NNReal) :
    Tendsto (fun n : ℕ => ∫ ω, clip cap (LCFSFinitePopulation.population (input ω) 1 (n : ℝ)) ∂P)
      atTop (𝓝 (∫ μ, clip cap (count 0 (LCFSOnPoissonSource.realize μ))
        ∂EquilibriumExponential.sourceLaw rate)) := by
  have hInt (n : ℕ) := hInput.hasLaw.integral_comp
    (((measurable_clip cap).comp (LCFSFinitePopulation.measurable_population 1 (n : ℝ))).aestronglyMeasurable)
  convert clip_limit hr hLoad cap using 1
  funext n
  simpa only [Function.comp_def] using hInt n
end ButterflyQueues.LCFSFiniteExpectation
