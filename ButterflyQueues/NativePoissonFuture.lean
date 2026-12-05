module
public import ButterflyQueues.StationaryCouplingBase
public import ButterflyQueues.LCFSBoundaryRouting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.NativePoissonFuture
open BilateralRenewal

theorem cut_eq_one (pair : Gaps × ℝ) (hPhase : 0 < pair.2) (hRoof : pair.2 < roof pair.1) :
    TailCoupling.timeCut (fun i => anchor pair.1 i - pair.2) 0 = 1 := by
  have hZero : ¬ (0 : ℝ) < anchor pair.1 0 - pair.2 := by rw [anchor_zero]; linarith
  have hOne : (0 : ℝ) < anchor pair.1 1 - pair.2 := by
    simpa [anchor, roof] using sub_pos.mpr hRoof
  have hExists : ∃ n : ℕ, (0 : ℝ) < anchor pair.1 (n : ℤ) - pair.2 := ⟨1, hOne⟩
  unfold TailCoupling.timeCut
  rw [ite_eq_right hZero, Nat.nth_zero_of_exists hExists]
  have hFind : Nat.find hExists = 1 := (Nat.find_eq_iff hExists).mpr ⟨hOne, fun n hn => by
    have hn0 : n = 0 := by omega
    simpa only [hn0, Nat.cast_zero] using hZero⟩
  rw [hFind]
  rfl

theorem ae_phase_strict {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, 0 < pair.2 ∧ pair.2 < roof pair.1 := by
  have hState : MeasurePreserving state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  filter_upwards [PoissonSourceDecoder.ae_good hr,
    hState.quasiMeasurePreserving.ae (ExponentialIndependentIncrements.source_no_atom_zero hr)]
    with pair hGood hAtom
  refine ⟨hGood.2.1.1, lt_of_le_of_ne hGood.2.1.2 ?_⟩
  intro hEq
  have hPoint : anchor pair.1 1 - pair.2 = 0 := by
    simpa [anchor, roof] using sub_eq_zero.mpr hEq.symm
  have hLe := (Measure.le_sum (fun i : ℤ => Measure.dirac (anchor pair.1 i - pair.2)) 1) {0}
  change (Measure.dirac (anchor pair.1 1 - pair.2)) {0} ≤ state pair {0} at hLe
  rw [hAtom, hPoint, Measure.dirac_apply_of_mem (by simp : (0 : ℝ) ∈ ({0} : Set ℝ))] at hLe
  exact not_le_of_gt (by norm_num : (0 : ENNReal) < 1) hLe

def future (pair : Gaps × ℝ) (n : ℕ) : ℝ :=
  anchor pair.1 (TailCoupling.timeCut (fun i => anchor pair.1 i - pair.2) 0 + (n : ℤ)) - pair.2

theorem measurable_future : Measurable future := by
  apply measurable_pi_iff.mpr
  intro n
  exact BilateralSelection.measurable_integer_eval
    (fun pair : Gaps × ℝ => fun i => anchor pair.1 i - pair.2)
    (fun i => ((measurable_anchor i).comp measurable_fst).sub measurable_snd)
    (fun pair => TailCoupling.timeCut (fun i => anchor pair.1 i - pair.2) 0 + (n : ℤ))
    ((TailCoupling.measurable_timeCut _
      (fun i => ((measurable_anchor i).comp measurable_fst).sub measurable_snd) 0).add_const _)

/-- The positive-time source used by the native stationary coupling
is the same indexed Poisson future as the LCFS boundary comparison. -/
theorem ae_future_eq {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      future pair = PoissonFutureStream.stream (state pair) := by
  filter_upwards [ae_phase_strict hr, PoissonSourceDecoder.decode_state_ae hr] with pair hp hd
  funext n
  unfold future PoissonFutureStream.stream PoissonFutureStream.time
  rw [cut_eq_one pair hp.1 hp.2, hd, add_comm (1 : ℤ)]

theorem future_preserving {rate : NNReal} (hr : 0 < rate) :
    MeasurePreserving future (PoissonOriginCalibration.samplingLaw rate)
      (LCFSBoundaryRouting.futureLaw rate) := by
  refine ⟨measurable_future, ?_⟩
  rw [Measure.map_congr (ae_future_eq hr)]
  change (PoissonOriginCalibration.samplingLaw rate).map (PoissonFutureStream.stream ∘ state) = _
  rw [← Measure.map_map (measurable_pi_iff.mpr PoissonFutureStream.measurable_stream) measurable_state,
    PoissonOriginCalibration.samplingLaw_map_state hr]
  rfl

theorem external_preserving (d : ℕ) {rate : NNReal} (hr : 0 < rate) :
    MeasurePreserving (@StationaryCouplingBase.external d)
      (Measure.infinitePi (fun _ : Butterfly.Address d => PoissonOriginCalibration.samplingLaw rate))
      (Measure.infinitePi (fun _ : Butterfly.Address d => LCFSBoundaryRouting.futureLaw rate)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  refine ⟨measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr
    (fun n => StationaryCouplingBase.measurable_external d v n)), ?_⟩
  change (Measure.infinitePi (fun _ : Butterfly.Address d => PoissonOriginCalibration.samplingLaw rate)).map
    (fun data v => future (data v)) = _
  rw [Measure.infinitePi_map_pi (fun _ : Butterfly.Address d => PoissonOriginCalibration.samplingLaw rate) (fun _ => measurable_future)]
  simp_rw [(future_preserving hr).map_eq]
end ButterflyQueues.NativePoissonFuture
