module
public import ButterflyQueues.BoundaryProtocol
public import ButterflyQueues.NativePoissonFuture
public import ButterflyQueues.LCFSFinitePopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BoundaryPoissonInput

def phase (pair : StationaryFirstLevel.Sample × ℝ) : BilateralRenewal.Gaps × ℝ :=
  (StationaryFirstLevel.gaps pair.1, pair.2)

theorem phase_preserving {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving phase (FirstLevelDepartureStreams.samplingLaw rate p)
      (PoissonOriginCalibration.samplingLaw rate) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact measurePreserving_fst.comp
    ((SourceRoutingFactorization.packPhase_preserving hr p).symm SourceRoutingFactorization.packPhaseEquiv)

/-- Boundary sources use a genuine positive-rate Poisson future;
inactive output ports never acquire a decoder fallback stream. -/
theorem external_preserving {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving BoundarySource.external (FirstLevelDepartureStreams.samplingLaw rate p)
      (LCFSBoundaryRouting.futureLaw rate) :=
  (NativePoissonFuture.future_preserving hr).comp (phase_preserving hr p)

theorem canonical_preserving (rate : NNReal) :
    MeasurePreserving (fun μ => LCFSFinitePopulation.arrival μ 1)
      (EquilibriumExponential.sourceLaw rate) (LCFSBoundaryRouting.futureLaw rate) := by
  have hEq : (fun μ => LCFSFinitePopulation.arrival μ 1) = PoissonFutureStream.stream := by
    funext μ n
    unfold LCFSFinitePopulation.arrival PoissonFutureStream.stream PoissonFutureStream.time
    rw [add_comm (n : ℤ) 1]
  rw [hEq]
  exact ⟨measurable_pi_iff.mpr PoissonFutureStream.measurable_stream, rfl⟩

theorem ae_external_regular {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate p,
      Monotone (BoundarySource.external pair) ∧ Tendsto (BoundarySource.external pair) atTop atTop := by
  have hState : MeasurePreserving BilateralRenewal.state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨BilateralRenewal.measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  have hReg : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      Monotone (NativePoissonFuture.future pair) ∧ Tendsto (NativePoissonFuture.future pair) atTop atTop := by
    filter_upwards [NativePoissonFuture.ae_future_eq hr,
      hState.quasiMeasurePreserving.ae (PoissonFutureStream.ae_future hr)] with pair he hf
    rw [he]
    exact ⟨PoissonFutureStream.monotone _, hf⟩
  exact (phase_preserving hr p).quasiMeasurePreserving.ae hReg
end ButterflyQueues.BoundaryPoissonInput
