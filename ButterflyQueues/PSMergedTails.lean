module
public import ButterflyQueues.PSStationaryTails
public import ButterflyQueues.NatMergePoints
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSMergedTails
open FiniteCountingWindows PSStationaryTails
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The two PS tails used by the finite FIFO comparison merge into a
finite-prefix modification of the actual downstream Poisson input.
The Poisson law of that input is supplied by the already proved joint
first-layer output law, rather than inferred from separate marginals. -/
theorem ae_reference_merge {leftRate rightRate totalRate : NNReal}
    (hLeft : 0 < leftRate) (hRight : 0 < rightRate) (hTotal : 0 < totalRate)
    (hLeftLoad : (leftRate : ℝ) < 1) (hRightLoad : (rightRate : ℝ) < 1)
    (left right : Ω → Measure (ℝ × ℝ))
    (hLawLeft : MeasurePreserving left P (PSCycles.pathLaw leftRate))
    (hLawRight : MeasurePreserving right P (PSCycles.pathLaw rightRate))
    (hLawMerge : MeasurePreserving
      (fun ω => LCFSCycles.departureProcess (left ω) + LCFSCycles.departureProcess (right ω))
      P (EquilibriumExponential.sourceLaw totalRate)) :
    ∀ᵐ ω ∂P, TailCoupling.Equivalent
      (mergeArrivals (replay (left ω)) (replay (right ω)))
      (PoissonFutureStream.stream
        (LCFSCycles.departureProcess (left ω) + LCFSCycles.departureProcess (right ω))) := by
  have hOutLeft := (PSReverseInput.departures_law hLeft hLeftLoad).comp hLawLeft
  have hOutRight := (PSReverseInput.departures_law hRight hRightLoad).comp hLawRight
  filter_upwards [hLawLeft.quasiMeasurePreserving.ae (replay_future hLeft hLeftLoad),
    hLawRight.quasiMeasurePreserving.ae (replay_future hRight hRightLoad),
    hOutLeft.quasiMeasurePreserving.ae (PoissonFutureStream.ae_future hLeft),
    hOutRight.quasiMeasurePreserving.ae (PoissonFutureStream.ae_future hRight),
    hOutLeft.quasiMeasurePreserving.ae (PoissonFutureCounts.ae_points hLeft),
    hOutRight.quasiMeasurePreserving.ae (PoissonFutureCounts.ae_points hRight),
    hLawMerge.quasiMeasurePreserving.ae (PoissonFutureCounts.ae_points hTotal)]
      with ω hReplayL hReplayR hFutureL hFutureR hPointsL hPointsR hPointsM
  have hMonoL : Monotone (output (left ω)) := PoissonFutureStream.monotone _
  have hMonoR : Monotone (output (right ω)) := PoissonFutureStream.monotone _
  have hEquiv := TailCoupling.merge_equivalent _ _ _ _
    (monotone_replay (left ω)) (monotone_replay (right ω)) hMonoL hMonoR
    (equivalent_output (left ω)) (equivalent_output (right ω))
    (fun t => (hReplayL.eventually (eventually_ge_atTop t)).exists)
    (fun t => (hReplayR.eventually (eventually_ge_atTop t)).exists)
  have hPoints : natMeasure (mergeArrivals (output (left ω)) (output (right ω))) =
      natMeasure (PoissonFutureStream.stream
        (LCFSCycles.departureProcess (left ω) + LCFSCycles.departureProcess (right ω))) := by
    rw [NatMergePoints.points_eq hMonoL hMonoR hFutureL hFutureR]
    simp only [output]
    simp only [Function.comp_apply] at hPointsL hPointsR
    rw [hPointsL, hPointsR, hPointsM, Measure.restrict_add]
  have hEqual := OrderedNatPoints.eq_of_points_eq
    (mergeArrivals_monotone _ _ hMonoL hMonoR) (PoissonFutureStream.monotone _) hPoints
  rwa [hEqual] at hEquiv
end ButterflyQueues.PSMergedTails
