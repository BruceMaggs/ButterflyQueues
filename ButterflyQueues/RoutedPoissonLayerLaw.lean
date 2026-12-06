module
public import ButterflyQueues.RoutedPoissonSourceLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RoutedPoissonLayerLaw
open RoutedPoissonSourceLaw
variable (A : Type*) [Fintype A]
abbrev Sample := A → (StationaryFirstLevel.Sample × ℝ)

def law (rate : ℝ≥0) (p : unitInterval) : Measure (Sample A) :=
  Measure.infinitePi (fun _ : A => FirstLevelDepartureStreams.samplingLaw rate p)

def ports (rate : ℝ≥0) (p : unitInterval) (sources : Sample A) (index : A × Bool) : Measure ℝ :=
  RoutedPoissonSourceLaw.ports (sources index.1) index.2

theorem measurable_ports (rate : ℝ≥0) (p : unitInterval) : Measurable (ports A rate p) :=
  measurable_pi_iff.mpr (fun index => (measurable_pi_apply index.2).comp
    ((RoutedPoissonSourceLaw.measurable_ports).comp (measurable_pi_apply index.1)))

/-- The complete family of original locally routed input measures has
independent Poisson port laws. No service discipline occurs here. -/
theorem joint_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    :
    (law A rate p).map (ports A rate p) =
      Measure.infinitePi (fun index : A × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (law A rate p) := by unfold law; infer_instance
  have hEval (v : A) : MeasurePreserving (fun sources : Sample A => sources v) (law A rate p)
      (FirstLevelDepartureStreams.samplingLaw rate p) := measurePreserving_eval_infinitePi _ v
  have hMarg (v : A) (port : Bool) :
      MeasurePreserving (fun sources : Sample A => RoutedPoissonSourceLaw.ports (sources v) port)
        (law A rate p) (EquilibriumExponential.sourceLaw (portRate rate p port)) :=
    (RoutedPoissonSourceLaw.input_preserving hr p port).comp (hEval v)
  have hRow (v : A) : MeasurePreserving (fun sources : Sample A => RoutedPoissonSourceLaw.ports (sources v))
      (law A rate p) (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) :=
    (show MeasurePreserving (RoutedPoissonSourceLaw.ports)
      (FirstLevelDepartureStreams.samplingLaw rate p)
      (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) from
      ⟨RoutedPoissonSourceLaw.measurable_ports, RoutedPoissonSourceLaw.joint_law hr p⟩).comp (hEval v)
  have hWithin (v : A) : iIndepFun
      (fun port (sources : Sample A) => RoutedPoissonSourceLaw.ports (sources v) port) (law A rate p) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (fun port => (hMarg v port).hasLaw)
      ((RoutedPoissonSourceLaw.measurable_ports).comp (measurable_pi_apply v)).aemeasurable).mpr (hRow v).hasLaw
  have hAcross : iIndepFun (fun v (sources : Sample A) => RoutedPoissonSourceLaw.ports (sources v))
      (law A rate p) := iIndepFun_infinitePi (fun _ => RoutedPoissonSourceLaw.measurable_ports)
  have hAll := iIndepFun_uncurry'
    (fun v port => (measurable_pi_apply port).comp
      ((RoutedPoissonSourceLaw.measurable_ports).comp (measurable_pi_apply v))) hAcross hWithin
  exact (hAll.hasLaw_infinitePi (fun index : A × Bool => (hMarg index.1 index.2).hasLaw)
    (measurable_ports A rate p).aemeasurable).map_eq

end ButterflyQueues.RoutedPoissonLayerLaw
