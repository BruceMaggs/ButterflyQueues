module
public import ButterflyQueues.PSStablePaths
public import ButterflyQueues.RoutedPoissonSourceLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSAuxiliarySwitch
open RoutedPoissonSourceLaw
abbrev Sample := Bool → PSStablePaths.Sample

def law (rate : NNReal) (p : unitInterval) : Measure Sample :=
  Measure.infinitePi (fun port => PSStablePaths.law (portRate rate p port))

theorem port_load (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) : (portRate rate p port : ℝ) < 1 := by
  rw [portRate, PoissonColourCounts.routing_rate]
  exact QueueInput.port_load_lt_one (NNReal.coe_nonneg rate) p hLoad port

theorem law_probability (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : IsProbabilityMeasure (law rate p) := by
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (port_load rate p hLoad port)
  unfold law
  infer_instance

def inputs (sample : Sample) (port : Bool) : Measure ℝ := LCFSCycles.arrivalProcess (sample port)
def outputs (sample : Sample) (port : Bool) : Measure ℝ := LCFSCycles.departureProcess (sample port)

theorem measurable_inputs : Measurable inputs :=
  measurable_pi_iff.mpr (fun port => LCFSCycles.measurable_arrivalProcess.comp (measurable_pi_apply port))
theorem measurable_outputs : Measurable outputs :=
  measurable_pi_iff.mpr (fun port => LCFSCycles.measurable_departureProcess.comp (measurable_pi_apply port))

theorem input_joint_law (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (law rate p).map inputs = Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (port_load rate p hLoad port)
  change (Measure.infinitePi _).map (fun sample port => LCFSCycles.arrivalProcess (sample port)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => LCFSCycles.measurable_arrivalProcess)]
  apply congrArg Measure.infinitePi
  funext port
  exact (PSStablePaths.input_preserving _ (port_load rate p hLoad port)).map_eq

theorem output_joint_law (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (law rate p).map outputs = Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (port_load rate p hLoad port)
  change (Measure.infinitePi _).map (fun sample port => LCFSCycles.departureProcess (sample port)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => LCFSCycles.measurable_departureProcess)]
  apply congrArg Measure.infinitePi
  funext port
  exact (PSStablePaths.output_preserving _ (port_load rate p hLoad port)).map_eq

/-- The PS auxiliary uses exactly the law of the two locally routed
external input streams, jointly, rather than only their separate rates. -/
theorem routed_input_law {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (law rate p).map inputs = (FirstLevelDepartureStreams.samplingLaw rate p).map RoutedPoissonSourceLaw.ports := by
  rw [input_joint_law rate p hLoad, RoutedPoissonSourceLaw.joint_law hr p]

def portPopulation (rate : NNReal) (p : unitInterval) (port : Bool) (sample : Sample) : ENNReal :=
  PSStablePaths.population (portRate rate p port) (sample port)
def population (rate : NNReal) (p : unitInterval) (sample : Sample) : ENNReal :=
  ∑ port : Bool, portPopulation rate p port sample

theorem measurable_portPopulation (rate : NNReal) (p : unitInterval) (port : Bool) :
    Measurable (portPopulation rate p port) :=
  (PSStablePaths.measurable_population _).comp (measurable_pi_apply port)

theorem port_population_mean (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    (∫⁻ sample, portPopulation rate p port sample ∂law rate p) =
      ENNReal.ofReal ((portRate rate p port : ℝ) / (1 - (portRate rate p port : ℝ))) := by
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (port_load rate p hLoad port)
  have hp := measurePreserving_eval_infinitePi (fun port => PSStablePaths.law (portRate rate p port)) port
  exact (hp.lintegral_comp (PSStablePaths.measurable_population _)).trans
    (PSStablePaths.population_mean _ (port_load rate p hLoad port))

theorem population_mean (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (∫⁻ sample, population rate p sample ∂law rate p) =
      ENNReal.ofReal (((rate : ℝ) * p) / (1 - (rate : ℝ) * p) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  unfold population
  rw [lintegral_finsetSum' Finset.univ (fun port _ => (measurable_portPopulation rate p port).aemeasurable)]
  simp_rw [port_population_mean rate p hLoad]
  simp only [Fintype.sum_bool]
  have hTrue : (portRate rate p true : ℝ) = (rate : ℝ) * p := by
    simp only [portRate, PoissonColourCounts.routing_rate, QueueInput.portProbability, ite_true]
  have hFalse : (portRate rate p false : ℝ) = (rate : ℝ) * (1 - (p : ℝ)) := by
    simp only [portRate, PoissonColourCounts.routing_rate, QueueInput.portProbability, Bool.false_eq_true, ite_false]
  rw [← hTrue, ← hFalse]
  rw [ENNReal.ofReal_add
    (div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr (port_load rate p hLoad true)).le)
    (div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr (port_load rate p hLoad false)).le)]
end ButterflyQueues.PSAuxiliarySwitch