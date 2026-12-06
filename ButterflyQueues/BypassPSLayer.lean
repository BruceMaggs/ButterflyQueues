module
public import ButterflyQueues.InstantaneousPaths
public import ButterflyQueues.ButterflyPoissonMerges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section

namespace ButterflyQueues.BypassPSLayer
open RoutedPoissonSourceLaw

/-! A mixed layer: straight outputs are genuine zero-duration transfers,
and diagonal outputs use the existing stationary unit-work PS construction.
Only the diagonal load is restricted. This is an auxiliary PS layer, not
a stationary FIFO butterfly construction. -/

def portLaw (rate : NNReal) (p : unitInterval) (port : Bool) : Measure PSStablePaths.Sample :=
  if port then PSStablePaths.law (portRate rate p true)
  else InstantaneousPaths.law (portRate rate p false)

theorem diagonal_rate (rate : NNReal) (p : unitInterval) :
    (portRate rate p true : ℝ) = (rate : ℝ) * p := by
  simp [portRate, PoissonColourCounts.routing_rate, QueueInput.portProbability]

theorem portLaw_probability (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (port : Bool) : IsProbabilityMeasure (portLaw rate p port) := by
  cases port
  · exact InstantaneousPaths.law_probability _
  · exact PSStablePaths.law_probability _ (by rwa [diagonal_rate])

theorem input_preserving (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (port : Bool) :
    MeasurePreserving LCFSCycles.arrivalProcess (portLaw rate p port)
      (EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  cases port
  · exact InstantaneousPaths.input_preserving _
  · exact PSStablePaths.input_preserving _ (by rwa [diagonal_rate])

theorem output_preserving (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (port : Bool) :
    MeasurePreserving LCFSCycles.departureProcess (portLaw rate p port)
      (EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  cases port
  · exact InstantaneousPaths.output_preserving _
  · exact PSStablePaths.output_preserving _ (by rwa [diagonal_rate])

variable (A : Type*)
abbrev Sample := (A × Bool) → PSStablePaths.Sample

def law (rate : NNReal) (p : unitInterval) : Measure (Sample A) :=
  Measure.infinitePi (fun index => portLaw rate p index.2)

theorem law_probability (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) : IsProbabilityMeasure (law A rate p) := by
  have : ∀ index : A × Bool, IsProbabilityMeasure (portLaw rate p index.2) :=
    fun index => portLaw_probability rate p hLoad index.2
  unfold law
  infer_instance

def inputs (sample : Sample A) (index : A × Bool) : Measure ℝ :=
  LCFSCycles.arrivalProcess (sample index)

def outputs (sample : Sample A) (index : A × Bool) : Measure ℝ :=
  LCFSCycles.departureProcess (sample index)

theorem measurable_inputs : Measurable (inputs A) :=
  measurable_pi_iff.mpr (fun index => LCFSCycles.measurable_arrivalProcess.comp (measurable_pi_apply index))

theorem measurable_outputs : Measurable (outputs A) :=
  measurable_pi_iff.mpr (fun index => LCFSCycles.measurable_departureProcess.comp (measurable_pi_apply index))

theorem input_joint_law (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) :
    (law A rate p).map (inputs A) = Measure.infinitePi
      (fun index : A × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have : ∀ index : A × Bool, IsProbabilityMeasure (portLaw rate p index.2) :=
    fun index => portLaw_probability rate p hLoad index.2
  change (Measure.infinitePi _).map (fun sample index => LCFSCycles.arrivalProcess (sample index)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => LCFSCycles.measurable_arrivalProcess)]
  exact congrArg Measure.infinitePi (funext (fun index => (input_preserving rate p hLoad index.2).map_eq))

theorem output_joint_law (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) :
    (law A rate p).map (outputs A) = Measure.infinitePi
      (fun index : A × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2)) := by
  have : ∀ index : A × Bool, IsProbabilityMeasure (portLaw rate p index.2) :=
    fun index => portLaw_probability rate p hLoad index.2
  change (Measure.infinitePi _).map (fun sample index => LCFSCycles.departureProcess (sample index)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => LCFSCycles.measurable_departureProcess)]
  exact congrArg Measure.infinitePi (funext (fun index => (output_preserving rate p hLoad index.2).map_eq))

def population (rate : NNReal) (p : unitInterval) (index : A × Bool) (sample : Sample A) : ENNReal :=
  if index.2 then PSStablePaths.population (portRate rate p true) (sample index) else 0

@[simp] theorem straight_population (rate : NNReal) (p : unitInterval) (v : A) (sample : Sample A) :
    population A rate p (v, false) sample = 0 := rfl

theorem diagonal_population_mean (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (v : A) :
    (∫⁻ sample, population A rate p (v, true) sample ∂law A rate p) =
      ENNReal.ofReal (((rate : ℝ) * p) / (1 - (rate : ℝ) * p)) := by
  have : ∀ index : A × Bool, IsProbabilityMeasure (portLaw rate p index.2) :=
    fun index => portLaw_probability rate p hLoad index.2
  have hp : MeasurePreserving (fun sample : Sample A => sample (v, true))
      (law A rate p) (PSStablePaths.law (portRate rate p true)) :=
    measurePreserving_eval_infinitePi (fun index : A × Bool => portLaw rate p index.2) (v, true)
  exact (hp.lintegral_comp (PSStablePaths.measurable_population _)).trans
    (by simpa only [diagonal_rate] using
      PSStablePaths.population_mean (portRate rate p true) (by rwa [diagonal_rate]))

end BypassPSLayer

namespace BypassPSMerges
open Butterfly

def arrivals {d : ℕ} (stage : Fin d) (sample : BypassPSLayer.Sample (Address d)) :
    Address d → Measure ℝ := ButterflyPoissonMerges.merge stage (BypassPSLayer.outputs _ sample)

/-- Both incoming ports, including instantaneous straight transfers, merge
to the full independent Poisson source law at the next level. No condition
on `λ(1-p)` is imposed. This includes `λ=0`, `p=0`, and `p=1`. -/
theorem arrivals_joint_law {d : ℕ} (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) :
    (BypassPSLayer.law (Address d) rate p).map (arrivals stage) =
      Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate) := by
  change (BypassPSLayer.law (Address d) rate p).map
    (ButterflyPoissonMerges.merge stage ∘ BypassPSLayer.outputs (Address d)) = _
  rw [← Measure.map_map (ButterflyPoissonMerges.measurable_merge stage)
    (BypassPSLayer.measurable_outputs _), BypassPSLayer.output_joint_law _ rate p hLoad,
    ButterflyPoissonMerges.reference_joint_law]

end BypassPSMerges
end ButterflyQueues
