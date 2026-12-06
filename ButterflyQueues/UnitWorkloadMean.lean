module
public import ButterflyQueues.UnitResidualWork
public import ButterflyQueues.LCFSPopulationMean
public import ButterflyQueues.PSSourceAllWindows
public import ButterflyQueues.PSFiniteWindowReversal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.UnitWorkloadMean
open BilateralRenewal UnitResidualWork
abbrev Sample := Gaps × ℝ

def population (p : Sample) : ℝ := (LCFSStationaryStack.current p.1 p.2).length
def workload (p : Sample) : ℝ := work (LCFSStationaryStack.current p.1 p.2)
def psWorkload (p : Sample) : ℝ := work (PSStationaryState.current p.1 p.2)
def output (p : Sample) : Measure ℝ := LCFSCycles.departureProcess (LCFSSourcePaths.records p)
def backward (p : Sample) : Sample := PoissonSourceDecoder.decode (PoissonDeparture.reflect (output p))
def backwardWorkload (p : Sample) : ℝ := psWorkload (backward p)

theorem measurable_population : Measurable population :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (FiniteListSpace.measurable_length.comp LCFSStationaryStack.measurable_current)
theorem measurable_workload : Measurable workload := measurable_work.comp LCFSStationaryStack.measurable_current
theorem measurable_psWorkload : Measurable psWorkload := measurable_work.comp PSStationaryState.measurable_current
theorem measurable_output : Measurable output := LCFSCycles.measurable_departureProcess.comp LCFSSourcePaths.measurable_records

theorem workload_eq {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    psWorkload =ᵐ[PoissonOriginCalibration.samplingLaw rate] workload := by
  filter_upwards [PSStationaryState.ae_sampling_stable hr hRate,
    PSStationaryState.ae_finite_past_representation hr hRate] with p hs hp
  obtain ⟨i, hi, _⟩ := hp 0
  simp only [add_zero] at hi
  have hLC : LCFSStationaryStack.Bracket p.1 p.2 i := hi
  exact (PSStationaryState.current_workload hs hi).trans (LCFSStationaryStack.current_workload hs hLC).symm

theorem output_preserving {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving output (PoissonOriginCalibration.samplingLaw rate) (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨measurable_output, ?_⟩
  change (PoissonOriginCalibration.samplingLaw rate).map (LCFSCycles.departureProcess ∘ LCFSSourcePaths.records) = _
  rw [← Measure.map_map LCFSCycles.measurable_departureProcess LCFSSourcePaths.measurable_records,
    LCFSSourcePaths.samplingLaw_map_records, ExponentialSourceReversal.lcfs_departure_source_law hr hRate]

theorem backward_preserving {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving backward (PoissonOriginCalibration.samplingLaw rate) (PoissonOriginCalibration.samplingLaw rate) :=
  (PoissonSourceDecoder.decode_preserving hr).comp
    ((ExponentialSourceReversal.source_reflection_preserving rate).comp (output_preserving hr hRate))

theorem population_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable population (PoissonOriginCalibration.samplingLaw rate) := by
  unfold population
  have hp : MeasurePreserving LCFSSourcePaths.jointObserve (PoissonOriginCalibration.samplingLaw rate)
      (LCFSSourcePaths.jointLaw rate) := ⟨LCFSSourcePaths.measurable_jointObserve, rfl⟩
  have h := hp.integrable_comp_of_integrable (LCFSPopulationMean.joint_population_integrable hr hRate)
  simpa only [Function.comp_def, population, ConcreteLCFSNode.state, LCFSSourcePaths.jointObserve,
    LCFSStationaryStack.observe, add_zero] using h

theorem population_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, population p ∂PoissonOriginCalibration.samplingLaw rate) = (rate : ℝ) / (1 - (rate : ℝ)) := by
  have hp : MeasurePreserving LCFSSourcePaths.jointObserve (PoissonOriginCalibration.samplingLaw rate)
      (LCFSSourcePaths.jointLaw rate) := ⟨LCFSSourcePaths.measurable_jointObserve, rfl⟩
  have hm : Measurable (fun o : LCFSSourcePaths.JointObservation => ((ConcreteLCFSNode.state 0 o).length : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (FiniteListSpace.measurable_length.comp (ConcreteLCFSNode.measurable_state 0))
  have h := LCFSBusyMean.integral_of_preserving hp hm
  rw [LCFSPopulationMean.joint_population_mean hr hRate] at h
  simpa only [Function.comp_def, population, ConcreteLCFSNode.state, LCFSSourcePaths.jointObserve,
    LCFSStationaryStack.observe, add_zero] using h

theorem workload_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable workload (PoissonOriginCalibration.samplingLaw rate) := by
  apply (population_integrable hr hRate).mono' measurable_workload.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ workload p from NNReal.coe_nonneg _)]
    exact work_le_length _ (LCFSStationaryStack.current_unit_bound _ _))

theorem psWorkload_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable psWorkload (PoissonOriginCalibration.samplingLaw rate) :=
  (workload_integrable hr hRate).congr (workload_eq hr hRate).symm

theorem population_balance {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ p ∂PoissonOriginCalibration.samplingLaw rate, population p = workload p + backwardWorkload p := by
  have hOutput := output_preserving hr hRate
  have hRef := (ExponentialSourceReversal.source_reflection_preserving rate).comp hOutput
  have hPS := hRef.quasiMeasurePreserving.ae (PSSourceAllWindows.source_reconstruction hr hRate)
  have hAtoms : ∀ᵐ p ∂PoissonOriginCalibration.samplingLaw rate, ∀ n : ℕ, output p {(n : ℝ)} = 0 :=
    (ae_all_iff).mpr (fun n => hOutput.quasiMeasurePreserving.ae
      (ExponentialIndependentIncrements.source_no_atom hr (n : ℝ)))
  filter_upwards [LCFSStationaryReconstruction.sampling_reconstruction hr hRate, hPS, hAtoms]
    with p hLC hPS hAtoms
  obtain ⟨N, hN⟩ := hPS
  have hEventually : ∀ᶠ n : ℕ in atTop,
      work (LCFSStackReversal.flip (LCFSStationaryStack.current p.1 p.2)) = backwardWorkload p := by
    filter_upwards [hLC, eventually_ge_atTop N] with n hLCn hn
    have hForward := hN (n : NNReal) (by exact_mod_cast hn)
    have hInput := PSFiniteWindowReversal.reflected_input (n : NNReal) (output p)
      (by simpa only [Nat.cast_zero] using hAtoms 0) (by simpa only [NNReal.coe_natCast] using hAtoms n)
    have hRealize : LCFSFiniteReconstruction.reconstruct (n : NNReal)
        (LCFSFiniteReconstruction.windowInput (n : NNReal) (output p)) =
          LCFSStackReversal.flip (LCFSStationaryStack.current p.1 p.2) := by
      have h := congrArg LCFSStackReversal.flip hLCn
      change LCFSStackReversal.flip (LCFSStackReversal.flip _) = _ at h
      rw [LCFSStackReversal.flip_involutive _] at h
      exact h
    have hWork := congrArg work hForward
    unfold PSSourcePastReplay.state at hWork
    simp only [Function.comp_apply] at hWork
    rw [hInput] at hWork
    change ((PSFiniteReconstruction.reconstruct _ _).sum : ℝ) = _ at hWork
    rw [reconstruct_sum, hRealize] at hWork
    simpa only [work, backwardWorkload, backward, psWorkload, PSJointQueue.stateFromInput, add_zero] using hWork
  obtain ⟨n, hFlip⟩ := hEventually.exists
  have hBalance := work_lcfs_flip (LCFSStationaryStack.current p.1 p.2) (LCFSStationaryStack.current_unit_bound _ _)
  rw [hFlip] at hBalance
  exact hBalance.symm
theorem backwardWorkload_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable backwardWorkload (PoissonOriginCalibration.samplingLaw rate) :=
  (backward_preserving hr hRate).integrable_comp_of_integrable (psWorkload_integrable hr hRate)

theorem backwardWorkload_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, backwardWorkload p ∂PoissonOriginCalibration.samplingLaw rate) =
      ∫ p, workload p ∂PoissonOriginCalibration.samplingLaw rate := by
  have h := LCFSBusyMean.integral_of_preserving (backward_preserving hr hRate) measurable_psWorkload
  exact h.trans (integral_congr_ae (workload_eq hr hRate))

/-- Mean of the common reflected unit-work workload. The derivation reuses
only established single-queue reference moments, not a network comparison. -/
theorem workload_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, workload p ∂PoissonOriginCalibration.samplingLaw rate) = (rate : ℝ) / (2 * (1 - (rate : ℝ))) := by
  have h := integral_congr_ae (population_balance hr hRate)
  rw [population_mean hr hRate, integral_add (workload_integrable hr hRate)
    (backwardWorkload_integrable hr hRate), backwardWorkload_mean hr hRate] at h
  calc
    (∫ p, workload p ∂PoissonOriginCalibration.samplingLaw rate) = ((rate : ℝ) / (1 - (rate : ℝ))) / 2 := by linarith
    _ = (rate : ℝ) / (2 * (1 - (rate : ℝ))) := by rw [div_div, mul_comm (1 - (rate : ℝ)) 2]

theorem psWorkload_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ p, psWorkload p ∂PoissonOriginCalibration.samplingLaw rate) = (rate : ℝ) / (2 * (1 - (rate : ℝ))) :=
  (integral_congr_ae (workload_eq hr hRate)).trans (workload_mean hr hRate)
end ButterflyQueues.UnitWorkloadMean