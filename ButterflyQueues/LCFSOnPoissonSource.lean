module
public import ButterflyQueues.PoissonSourceDecoder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSOnPoissonSource

/-- The whole source-driven stationary LCFS marked path and residual-stack
trajectory, constructed as a measurable function of its arrival measure. -/
def realize (μ : Measure ℝ) : LCFSSourcePaths.JointObservation :=
  LCFSSourcePaths.jointObserve (PoissonSourceDecoder.decode μ)

theorem measurable_realize : Measurable realize :=
  LCFSSourcePaths.measurable_jointObserve.comp PoissonSourceDecoder.measurable_decode

theorem preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving realize (EquilibriumExponential.sourceLaw rate) (LCFSSourcePaths.jointLaw rate) := by
  refine ⟨measurable_realize, ?_⟩
  change (EquilibriumExponential.sourceLaw rate).map
    (LCFSSourcePaths.jointObserve ∘ PoissonSourceDecoder.decode) = _
  rw [← Measure.map_map LCFSSourcePaths.measurable_jointObserve PoissonSourceDecoder.measurable_decode,
    (PoissonSourceDecoder.decode_preserving hr).map_eq]
  rfl

/-- This construction keeps the supplied external arrival process itself,
not merely an independent Poisson process with the same rate. -/
theorem arrivals_eq {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ConcreteLCFSNode.arrivals (realize μ) = μ := by
  filter_upwards [PoissonSourceDecoder.state_decode_ae hr] with μ hμ
  change LCFSCycles.arrivalProcess (LCFSSourcePaths.records (PoissonSourceDecoder.decode μ)) = μ
  rw [LCFSSourcePaths.records_arrivals, hμ]

def output (μ : Measure ℝ) : Measure ℝ := ConcreteLCFSNode.departures (realize μ)

theorem measurable_output : Measurable output :=
  ConcreteLCFSNode.measurable_departures.comp measurable_realize

/-- The full output point-measure law is the original Poisson source law,
not just its separate interval-count marginals. -/
theorem output_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving output (EquilibriumExponential.sourceLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
  have hd : MeasurePreserving ConcreteLCFSNode.departures (LCFSSourcePaths.jointLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
    refine ⟨ConcreteLCFSNode.measurable_departures, ?_⟩
    change (LCFSSourcePaths.jointLaw rate).map (LCFSCycles.departureProcess ∘ Prod.fst) = _
    rw [← Measure.map_map LCFSCycles.measurable_departureProcess measurable_fst,
      LCFSSourcePaths.jointLaw_path_marginal, ExponentialSourceReversal.lcfs_departure_source_law hr hRate]
  exact hd.comp (preserving hr)

theorem poisson_output {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson output rate (EquilibriumExponential.sourceLaw rate) :=
  (ConcreteLCFSNode.poisson_output hr hRate).precomp realize (preserving hr)

theorem population_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫⁻ μ, ((ConcreteLCFSNode.state 0 (realize μ)).length : ℝ≥0∞)
      ∂EquilibriumExponential.sourceLaw rate) = ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have hm : Measurable (fun observation : LCFSSourcePaths.JointObservation =>
      ((ConcreteLCFSNode.state 0 observation).length : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (FiniteListSpace.measurable_length.comp (ConcreteLCFSNode.measurable_state 0))
  calc
    _ = ∫⁻ observation, ((ConcreteLCFSNode.state 0 observation).length : ℝ≥0∞)
        ∂LCFSSourcePaths.jointLaw rate := (preserving hr).lintegral_comp hm
    _ = _ := LCFSPopulationMean.joint_population_lintegral hr hRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem preserving_on_input {rate : ℝ≥0} (hr : 0 < rate) (input : Ω → Measure ℝ)
    (hInput : MeasurePreserving input P (EquilibriumExponential.sourceLaw rate)) :
    MeasurePreserving (realize ∘ input) P (LCFSSourcePaths.jointLaw rate) :=
  (preserving hr).comp hInput

theorem same_input {rate : ℝ≥0} (hr : 0 < rate) (input : Ω → Measure ℝ)
    (hInput : MeasurePreserving input P (EquilibriumExponential.sourceLaw rate)) :
    ∀ᵐ ω ∂P, ConcreteLCFSNode.arrivals (realize (input ω)) = input ω :=
  hInput.quasiMeasurePreserving.ae (arrivals_eq hr)

/-- Independent input streams produce independent full LCFS queue paths,
so their output streams remain independent as well. -/
theorem independent_paths {ι : Type*} (input : ι → Ω → Measure ℝ)
    (hInput : iIndepFun input P) : iIndepFun (fun i => realize ∘ input i) P :=
  hInput.comp (fun _ => realize) (fun _ => measurable_realize)

theorem independent_outputs {ι : Type*} (input : ι → Ω → Measure ℝ)
    (hInput : iIndepFun input P) : iIndepFun (fun i => output ∘ input i) P :=
  hInput.comp (fun _ => output) (fun _ => measurable_output)
end ButterflyQueues.LCFSOnPoissonSource
