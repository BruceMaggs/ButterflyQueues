module
public import ButterflyQueues.LCFSStableSource
public import ButterflyQueues.RoutedPoissonSourceLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSRoutedSwitch
open RoutedPoissonSourceLaw
abbrev Sample := StationaryFirstLevel.Sample × ℝ

def queues (rate : ℝ≥0) (p : unitInterval) (pair : Sample) (port : Bool) : LCFSSourcePaths.JointObservation :=
  LCFSStableSource.realize (portRate rate p port) (RoutedPoissonWindows.input port pair)

theorem measurable_queues (rate : ℝ≥0) (p : unitInterval) : Measurable (queues rate p) :=
  measurable_pi_iff.mpr (fun port => (LCFSStableSource.measurable_realize _).comp
    (RoutedPoissonWindows.measurable_input port))

theorem port_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    MeasurePreserving (fun pair => queues rate p pair port) (FirstLevelDepartureStreams.samplingLaw rate p)
      (LCFSStableSource.law (portRate rate p port)) :=
  (LCFSStableSource.preserving _).comp (input_preserving hr p port)

theorem same_inputs {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate p, ∀ port,
      ConcreteLCFSNode.arrivals (queues rate p pair port) = RoutedPoissonWindows.input port pair := by
  apply ae_all_iff.mpr
  intro port
  exact (input_preserving hr p port).quasiMeasurePreserving.ae (LCFSStableSource.arrivals_eq _)

def outputs (rate : ℝ≥0) (p : unitInterval) (pair : Sample) (port : Bool) : Measure ℝ :=
  LCFSStableSource.output (portRate rate p port) (RoutedPoissonWindows.input port pair)

theorem measurable_outputs (rate : ℝ≥0) (p : unitInterval) : Measurable (outputs rate p) :=
  measurable_pi_iff.mpr (fun port => (LCFSStableSource.measurable_output _).comp
    (RoutedPoissonWindows.measurable_input port))

theorem port_load (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    (portRate rate p port : ℝ) < 1 := by
  rw [portRate, PoissonColourCounts.routing_rate]
  exact QueueInput.port_load_lt_one (NNReal.coe_nonneg rate) p hLoad port

theorem output_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    MeasurePreserving (fun pair => outputs rate p pair port) (FirstLevelDepartureStreams.samplingLaw rate p)
      (EquilibriumExponential.sourceLaw (portRate rate p port)) :=
  (LCFSStableSource.output_preserving _ (port_load rate p hLoad port)).comp (input_preserving hr p port)

/-- The actual LCFS output queues of a switch have jointly independent
Poisson departure measures on the original source and routing space. -/
theorem output_joint_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (FirstLevelDepartureStreams.samplingLaw rate p).map (outputs rate p) =
      Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have hInd := (independent_ports hr p).comp
    (fun port => LCFSStableSource.output (portRate rate p port)) (fun port => LCFSStableSource.measurable_output _)
  exact (hInd.hasLaw_infinitePi (fun port => (output_preserving hr p hLoad port).hasLaw)
    (measurable_outputs rate p).aemeasurable).map_eq

def portPopulation (rate : ℝ≥0) (p : unitInterval) (port : Bool) (pair : Sample) : ℝ≥0∞ :=
  LCFSStableSource.population (portRate rate p port) (RoutedPoissonWindows.input port pair)

theorem measurable_portPopulation (rate : ℝ≥0) (p : unitInterval) (port : Bool) :
    Measurable (portPopulation rate p port) :=
  (LCFSStableSource.measurable_population _).comp (RoutedPoissonWindows.measurable_input port)

theorem port_population_mean {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    (∫⁻ pair, portPopulation rate p port pair ∂FirstLevelDepartureStreams.samplingLaw rate p) =
      ENNReal.ofReal ((portRate rate p port : ℝ) / (1 - (portRate rate p port : ℝ))) := by
  calc
    _ = ∫⁻ μ, LCFSStableSource.population (portRate rate p port) μ
        ∂EquilibriumExponential.sourceLaw (portRate rate p port) :=
      (input_preserving hr p port).lintegral_comp (LCFSStableSource.measurable_population _)
    _ = _ := LCFSStableSource.population_mean _ (port_load rate p hLoad port)

def population (rate : ℝ≥0) (p : unitInterval) (pair : Sample) : ℝ≥0∞ :=
  ∑ port : Bool, portPopulation rate p port pair

/-- Exact stationary physical population of the two LCFS output queues,
including both jobs in service. This is the auxiliary mean required by
the butterfly delay recurrence, with the paper's full load condition. -/
theorem population_mean {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (∫⁻ pair, population rate p pair ∂FirstLevelDepartureStreams.samplingLaw rate p) =
      ENNReal.ofReal (((rate : ℝ) * p) / (1 - (rate : ℝ) * p) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  unfold population
  rw [lintegral_finsetSum' Finset.univ (fun port _ => (measurable_portPopulation rate p port).aemeasurable)]
  simp_rw [port_population_mean hr p hLoad]
  simp only [Fintype.sum_bool]
  have hTrue : (portRate rate p true : ℝ) = (rate : ℝ) * p := by
    simp only [portRate, PoissonColourCounts.routing_rate, QueueInput.portProbability, ite_true]
  have hFalse : (portRate rate p false : ℝ) = (rate : ℝ) * (1 - (p : ℝ)) := by
    simp only [portRate, PoissonColourCounts.routing_rate, QueueInput.portProbability, Bool.false_eq_true, ite_false]
  rw [← hTrue, ← hFalse]
  rw [ENNReal.ofReal_add
    (div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr (port_load rate p hLoad true)).le)
    (div_nonneg (NNReal.coe_nonneg _) (sub_pos.mpr (port_load rate p hLoad false)).le)]
end ButterflyQueues.LCFSRoutedSwitch
