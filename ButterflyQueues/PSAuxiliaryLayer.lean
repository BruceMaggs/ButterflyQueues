module
public import ButterflyQueues.PSAuxiliarySwitch
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSAuxiliaryLayer
open RoutedPoissonSourceLaw
variable (A : Type*) [Fintype A]
abbrev Sample := A → PSAuxiliarySwitch.Sample

def law (rate : ℝ≥0) (p : unitInterval) : Measure (Sample A) :=
  Measure.infinitePi (fun _ : A => PSAuxiliarySwitch.law rate p)

def outputs (rate : ℝ≥0) (p : unitInterval) (sources : Sample A) (index : A × Bool) : Measure ℝ :=
  PSAuxiliarySwitch.outputs (sources index.1) index.2

theorem measurable_outputs (rate : ℝ≥0) (p : unitInterval) : Measurable (outputs A rate p) :=
  measurable_pi_iff.mpr (fun index => (measurable_pi_apply index.2).comp
    ((PSAuxiliarySwitch.measurable_outputs).comp (measurable_pi_apply index.1)))

/-- All output queues in the actual PS first level have jointly
independent Poisson departure measures with the original joint Poisson input and local-arrival routing law. Empty ports are included. -/
theorem output_joint_law (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (law A rate p).map (outputs A rate p) =
      Measure.infinitePi (fun index : A × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (law A rate p) := by unfold law; infer_instance
  have hEval (v : A) : MeasurePreserving (fun sources : Sample A => sources v) (law A rate p)
      (PSAuxiliarySwitch.law rate p) := measurePreserving_eval_infinitePi _ v
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (PSAuxiliarySwitch.port_load rate p hLoad port)
  have hMarg (v : A) (port : Bool) :
      MeasurePreserving (fun sources : Sample A => PSAuxiliarySwitch.outputs (sources v) port)
        (law A rate p) (EquilibriumExponential.sourceLaw (portRate rate p port)) :=
    by
      have hp : MeasurePreserving (fun sample : PSAuxiliarySwitch.Sample => sample port)
          (PSAuxiliarySwitch.law rate p) (PSStablePaths.law (portRate rate p port)) :=
        measurePreserving_eval_infinitePi _ port
      exact ((PSStablePaths.output_preserving _ (PSAuxiliarySwitch.port_load rate p hLoad port)).comp hp).comp (hEval v)
  have hRow (v : A) : MeasurePreserving (fun sources : Sample A => PSAuxiliarySwitch.outputs (sources v))
      (law A rate p) (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) :=
    (show MeasurePreserving (PSAuxiliarySwitch.outputs)
      (PSAuxiliarySwitch.law rate p)
      (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) from
      ⟨PSAuxiliarySwitch.measurable_outputs, PSAuxiliarySwitch.output_joint_law rate p hLoad⟩).comp (hEval v)
  have hWithin (v : A) : iIndepFun
      (fun port (sources : Sample A) => PSAuxiliarySwitch.outputs (sources v) port) (law A rate p) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun port => (hMarg v port).hasLaw)
      ((PSAuxiliarySwitch.measurable_outputs).comp (measurable_pi_apply v)).aemeasurable).mpr (hRow v).hasLaw
  have hAcross : iIndepFun (fun v (sources : Sample A) => PSAuxiliarySwitch.outputs (sources v))
      (law A rate p) := iIndepFun_infinitePi (fun _ => PSAuxiliarySwitch.measurable_outputs)
  have hAll := iIndepFun_uncurry'
    (fun v port => (measurable_pi_apply port).comp
      ((PSAuxiliarySwitch.measurable_outputs).comp (measurable_pi_apply v))) hAcross hWithin
  exact (hAll.hasLaw_infinitePi (fun index : A × Bool => (hMarg index.1 index.2).hasLaw)
    (measurable_outputs A rate p).aemeasurable).map_eq

def inputs (rate : ℝ≥0) (p : unitInterval) (sources : Sample A) (index : A × Bool) : Measure ℝ :=
  PSAuxiliarySwitch.inputs (sources index.1) index.2

theorem measurable_inputs (rate : ℝ≥0) (p : unitInterval) : Measurable (inputs A rate p) :=
  measurable_pi_iff.mpr (fun index => (measurable_pi_apply index.2).comp
    ((PSAuxiliarySwitch.measurable_inputs).comp (measurable_pi_apply index.1)))

/-- All input queues in the actual PS first level have jointly
independent Poisson arrival measures with the original joint Poisson input and local-arrival routing law. Empty ports are included. -/
theorem input_joint_law (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (law A rate p).map (inputs A rate p) =
      Measure.infinitePi (fun index : A × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (law A rate p) := by unfold law; infer_instance
  have hEval (v : A) : MeasurePreserving (fun sources : Sample A => sources v) (law A rate p)
      (PSAuxiliarySwitch.law rate p) := measurePreserving_eval_infinitePi _ v
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (PSAuxiliarySwitch.port_load rate p hLoad port)
  have hMarg (v : A) (port : Bool) :
      MeasurePreserving (fun sources : Sample A => PSAuxiliarySwitch.inputs (sources v) port)
        (law A rate p) (EquilibriumExponential.sourceLaw (portRate rate p port)) :=
    by
      have hp : MeasurePreserving (fun sample : PSAuxiliarySwitch.Sample => sample port)
          (PSAuxiliarySwitch.law rate p) (PSStablePaths.law (portRate rate p port)) :=
        measurePreserving_eval_infinitePi _ port
      exact ((PSStablePaths.input_preserving _ (PSAuxiliarySwitch.port_load rate p hLoad port)).comp hp).comp (hEval v)
  have hRow (v : A) : MeasurePreserving (fun sources : Sample A => PSAuxiliarySwitch.inputs (sources v))
      (law A rate p) (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) :=
    (show MeasurePreserving (PSAuxiliarySwitch.inputs)
      (PSAuxiliarySwitch.law rate p)
      (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) from
      ⟨PSAuxiliarySwitch.measurable_inputs, PSAuxiliarySwitch.input_joint_law rate p hLoad⟩).comp (hEval v)
  have hWithin (v : A) : iIndepFun
      (fun port (sources : Sample A) => PSAuxiliarySwitch.inputs (sources v) port) (law A rate p) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun port => (hMarg v port).hasLaw)
      ((PSAuxiliarySwitch.measurable_inputs).comp (measurable_pi_apply v)).aemeasurable).mpr (hRow v).hasLaw
  have hAcross : iIndepFun (fun v (sources : Sample A) => PSAuxiliarySwitch.inputs (sources v))
      (law A rate p) := iIndepFun_infinitePi (fun _ => PSAuxiliarySwitch.measurable_inputs)
  have hAll := iIndepFun_uncurry'
    (fun v port => (measurable_pi_apply port).comp
      ((PSAuxiliarySwitch.measurable_inputs).comp (measurable_pi_apply v))) hAcross hWithin
  exact (hAll.hasLaw_infinitePi (fun index : A × Bool => (hMarg index.1 index.2).hasLaw)
    (measurable_inputs A rate p).aemeasurable).map_eq

def population (rate : ℝ≥0) (p : unitInterval) (v : A) (sources : Sample A) : ℝ≥0∞ :=
  PSAuxiliarySwitch.population rate p (sources v)

/-- The physical expected population of every switch in the constructed
PS first level is exactly the expression used in the butterfly bound. -/
theorem population_mean (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (v : A) :
    (∫⁻ sources, population A rate p v sources ∂law A rate p) =
      ENNReal.ofReal (((rate : ℝ) * p) / (1 - (rate : ℝ) * p) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (law A rate p) := by unfold law; infer_instance
  have hEval : MeasurePreserving (fun sources : Sample A => sources v) (law A rate p)
      (PSAuxiliarySwitch.law rate p) := measurePreserving_eval_infinitePi _ v
  have hm : Measurable (PSAuxiliarySwitch.population rate p) :=
    Finset.measurable_sum _ (fun port _ => PSAuxiliarySwitch.measurable_portPopulation rate p port)
  exact (hEval.lintegral_comp hm).trans (PSAuxiliarySwitch.population_mean rate p hLoad)
end ButterflyQueues.PSAuxiliaryLayer
