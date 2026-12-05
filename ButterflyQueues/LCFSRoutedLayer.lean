module
public import ButterflyQueues.LCFSRoutedSwitch
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSRoutedLayer
open RoutedPoissonSourceLaw
variable (A : Type*) [Fintype A]
abbrev Sample := A → LCFSRoutedSwitch.Sample

def law (rate : ℝ≥0) (p : unitInterval) : Measure (Sample A) :=
  Measure.infinitePi (fun _ : A => FirstLevelDepartureStreams.samplingLaw rate p)

def outputs (rate : ℝ≥0) (p : unitInterval) (sources : Sample A) (index : A × Bool) : Measure ℝ :=
  LCFSRoutedSwitch.outputs rate p (sources index.1) index.2

theorem measurable_outputs (rate : ℝ≥0) (p : unitInterval) : Measurable (outputs A rate p) :=
  measurable_pi_iff.mpr (fun index => (measurable_pi_apply index.2).comp
    ((LCFSRoutedSwitch.measurable_outputs rate p).comp (measurable_pi_apply index.1)))

/-- All output queues in the actual LCFS first level have jointly
independent Poisson departure measures under the original iid source
and local-arrival routing law. Empty ports are included. -/
theorem output_joint_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (law A rate p).map (outputs A rate p) =
      Measure.infinitePi (fun index : A × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (law A rate p) := by unfold law; infer_instance
  have hEval (v : A) : MeasurePreserving (fun sources : Sample A => sources v) (law A rate p)
      (FirstLevelDepartureStreams.samplingLaw rate p) := measurePreserving_eval_infinitePi _ v
  have hMarg (v : A) (port : Bool) :
      MeasurePreserving (fun sources : Sample A => LCFSRoutedSwitch.outputs rate p (sources v) port)
        (law A rate p) (EquilibriumExponential.sourceLaw (portRate rate p port)) :=
    (LCFSRoutedSwitch.output_preserving hr p hLoad port).comp (hEval v)
  have hRow (v : A) : MeasurePreserving (fun sources : Sample A => LCFSRoutedSwitch.outputs rate p (sources v))
      (law A rate p) (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) :=
    (show MeasurePreserving (LCFSRoutedSwitch.outputs rate p)
      (FirstLevelDepartureStreams.samplingLaw rate p)
      (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) from
      ⟨LCFSRoutedSwitch.measurable_outputs rate p, LCFSRoutedSwitch.output_joint_law hr p hLoad⟩).comp (hEval v)
  have hWithin (v : A) : iIndepFun
      (fun port (sources : Sample A) => LCFSRoutedSwitch.outputs rate p (sources v) port) (law A rate p) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun port => (hMarg v port).hasLaw)
      ((LCFSRoutedSwitch.measurable_outputs rate p).comp (measurable_pi_apply v)).aemeasurable).mpr (hRow v).hasLaw
  have hAcross : iIndepFun (fun v (sources : Sample A) => LCFSRoutedSwitch.outputs rate p (sources v))
      (law A rate p) := iIndepFun_infinitePi (fun _ => LCFSRoutedSwitch.measurable_outputs rate p)
  have hAll := iIndepFun_uncurry'
    (fun v port => (measurable_pi_apply port).comp
      ((LCFSRoutedSwitch.measurable_outputs rate p).comp (measurable_pi_apply v))) hAcross hWithin
  exact (hAll.hasLaw_infinitePi (fun index : A × Bool => (hMarg index.1 index.2).hasLaw)
    (measurable_outputs A rate p).aemeasurable).map_eq

def population (rate : ℝ≥0) (p : unitInterval) (v : A) (sources : Sample A) : ℝ≥0∞ :=
  LCFSRoutedSwitch.population rate p (sources v)

/-- The physical expected population of every switch in the constructed
LCFS first level is exactly the expression used in the butterfly bound. -/
theorem population_mean {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (v : A) :
    (∫⁻ sources, population A rate p v sources ∂law A rate p) =
      ENNReal.ofReal (((rate : ℝ) * p) / (1 - (rate : ℝ) * p) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (law A rate p) := by unfold law; infer_instance
  have hEval : MeasurePreserving (fun sources : Sample A => sources v) (law A rate p)
      (FirstLevelDepartureStreams.samplingLaw rate p) := measurePreserving_eval_infinitePi _ v
  have hm : Measurable (LCFSRoutedSwitch.population rate p) :=
    Finset.measurable_sum _ (fun port _ => LCFSRoutedSwitch.measurable_portPopulation rate p port)
  exact (hEval.lintegral_comp hm).trans (LCFSRoutedSwitch.population_mean hr p hLoad)
end ButterflyQueues.LCFSRoutedLayer
