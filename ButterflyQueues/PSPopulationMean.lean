module
public import ButterflyQueues.UnitWorkloadMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSPopulationMean
open UnitResidualWork

def sourceWorkload (μ : Measure ℝ) : ℝ := work (PSJointQueue.stateFromInput 0 μ)
def workload (p : Measure (ℝ × ℝ)) : ℝ := work (PSJointQueue.pathState 0 p)
def reflectedWorkload (p : Measure (ℝ × ℝ)) : ℝ := work (PSRegularTrace.flip (PSJointQueue.pathState 0 p))
def population (p : Measure (ℝ × ℝ)) : ℝ := (PSJointQueue.pathState 0 p).length

theorem measurable_sourceWorkload : Measurable sourceWorkload := measurable_work.comp (PSJointQueue.measurable_stateFromInput 0)
theorem measurable_workload : Measurable workload := measurable_work.comp (PSJointQueue.measurable_pathState 0)
theorem measurable_population : Measurable population :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (FiniteListSpace.measurable_length.comp (PSJointQueue.measurable_pathState 0))

theorem sourceWorkload_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable sourceWorkload (EquilibriumExponential.sourceLaw rate) := by
  unfold sourceWorkload
  have h := (PoissonSourceDecoder.decode_preserving hr).integrable_comp_of_integrable
    (UnitWorkloadMean.psWorkload_integrable hr hRate)
  simpa only [Function.comp_def, sourceWorkload, UnitWorkloadMean.psWorkload,
    PSJointQueue.stateFromInput, add_zero] using h

theorem sourceWorkload_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ μ, sourceWorkload μ ∂EquilibriumExponential.sourceLaw rate) = (rate : ℝ) / (2 * (1 - (rate : ℝ))) := by
  have h := LCFSBusyMean.integral_of_preserving (PoissonSourceDecoder.decode_preserving hr)
    UnitWorkloadMean.measurable_psWorkload
  rw [UnitWorkloadMean.psWorkload_mean hr hRate] at h
  simpa only [sourceWorkload, UnitWorkloadMean.psWorkload, PSJointQueue.stateFromInput, add_zero] using h

theorem workload_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable workload (PSCycles.pathLaw rate) :=
  (PSCycleInput.arrivals_law hr hRate).integrable_comp_of_integrable (sourceWorkload_integrable hr hRate)

theorem workload_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, workload p ∂PSCycles.pathLaw rate) = (rate : ℝ) / (2 * (1 - (rate : ℝ))) :=
  (LCFSBusyMean.integral_of_preserving (PSCycleInput.arrivals_law hr hRate) measurable_sourceWorkload).trans
    (sourceWorkload_mean hr hRate)

theorem reflectedWorkload_eq {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    reflectedWorkload =ᵐ[PSCycles.pathLaw rate] (workload ∘ LCFSCycles.reversePath) := by
  filter_upwards [PSStationaryReversal.state_reversed hr hRate] with p hp
  exact (congrArg work hp).symm

theorem reflectedWorkload_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable reflectedWorkload (PSCycles.pathLaw rate) :=
  ((PSCycles.pathLaw_reverse_preserving hr hRate).integrable_comp_of_integrable
    (workload_integrable hr hRate)).congr (reflectedWorkload_eq hr hRate).symm

theorem reflectedWorkload_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, reflectedWorkload p ∂PSCycles.pathLaw rate) = ∫ p, workload p ∂PSCycles.pathLaw rate :=
  (integral_congr_ae (reflectedWorkload_eq hr hRate)).trans
    (LCFSBusyMean.integral_of_preserving (PSCycles.pathLaw_reverse_preserving hr hRate) measurable_workload)

theorem population_identity (p : Measure (ℝ × ℝ)) : workload p + reflectedWorkload p = population p := by
  apply work_ps_flip
  exact PSStationaryState.current_unit_bound _ _

theorem population_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable population (PSCycles.pathLaw rate) := by
  have he : population = (fun p => workload p + reflectedWorkload p) := funext (fun p => (population_identity p).symm)
  rw [he]
  exact (workload_integrable hr hRate).add (reflectedWorkload_integrable hr hRate)

/-- Exact stationary mean population of the actual unit-work PS queue,
including the packet in service. This is not a candidate-law calculation. -/
theorem population_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, population p ∂PSCycles.pathLaw rate) = (rate : ℝ) / (1 - (rate : ℝ)) := by
  have he : population = (fun p => workload p + reflectedWorkload p) := funext (fun p => (population_identity p).symm)
  rw [he, integral_add (workload_integrable hr hRate) (reflectedWorkload_integrable hr hRate),
    reflectedWorkload_mean hr hRate, workload_mean hr hRate]
  field_simp [ne_of_gt (sub_pos.mpr hRate)]
  ring

theorem population_lintegral {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫⁻ p, ((PSJointQueue.pathState 0 p).length : ENNReal) ∂PSCycles.pathLaw rate) =
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have h := ofReal_integral_eq_lintegral_ofReal (population_integrable hr hRate)
    (Eventually.of_forall (fun p => Nat.cast_nonneg (PSJointQueue.pathState 0 p).length))
  rw [population_mean hr hRate] at h
  simpa only [population, ENNReal.ofReal_natCast] using h.symm

theorem meanBound {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.MeanBound (PSQuasiReversibility.certified rate hr hRate).toQueue
      ((rate : ℝ) / (1 - (rate : ℝ))) := by
  exact ⟨population_integrable hr hRate, (population_mean hr hRate).le⟩

theorem zero_meanBound : QuasiReversibleNode.MeanBound PSQuasiReversibility.certifiedZero.toQueue 0 := by
  constructor
  · simp only [PSQuasiReversibility.certifiedZero, PSQuasiReversibility.zeroQueue, List.length_nil, Nat.cast_zero]
    change Integrable (fun _ : Unit => (0 : ℝ)) (Measure.dirac ())
    exact integrable_const 0
  · simp only [PSQuasiReversibility.certifiedZero, PSQuasiReversibility.zeroQueue, List.length_nil, Nat.cast_zero]
    change (∫ _ : Unit, (0 : ℝ) ∂Measure.dirac ()) ≤ 0
    simp

theorem meanBoundStable (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.MeanBound (PSQuasiReversibility.certifiedStable rate hRate).toQueue
      ((rate : ℝ) / (1 - (rate : ℝ))) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    simpa [PSQuasiReversibility.certifiedStable] using zero_meanBound
  · simpa only [PSQuasiReversibility.certifiedStable, dite_eq_right hz] using
      (meanBound (pos_iff_ne_zero.mpr hz) hRate)
theorem zero_mean :
    (∫ sample, (PSQuasiReversibility.certifiedZero.population
      (PSQuasiReversibility.certifiedZero.state 0 sample) : ℝ) ∂PSQuasiReversibility.certifiedZero.law) = 0 := by
  simp only [PSQuasiReversibility.certifiedZero, PSQuasiReversibility.zeroQueue, List.length_nil, Nat.cast_zero]
  change (∫ _ : Unit, (0 : ℝ) ∂Measure.dirac ()) = 0
  simp
end ButterflyQueues.PSPopulationMean