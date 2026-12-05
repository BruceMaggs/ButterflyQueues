module
public import ButterflyQueues.LCFSStationaryTails
public import ButterflyQueues.NatMergePoints
public import ButterflyQueues.ButterflyPoissonMerges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSMergedTails
open BilateralRenewal FiniteCountingWindows

theorem restrict_later {μ ν : Measure ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : μ.restrict (Ioi s) = ν.restrict (Ioi s)) : μ.restrict (Ioi t) = ν.restrict (Ioi t) := by
  have h' := congrArg (fun ξ : Measure ℝ => ξ.restrict (Ioi t)) h
  have hSub : Ioi t ⊆ Ioi s := fun _ hx => lt_of_le_of_lt hst hx
  simpa only [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hSub] using h'

/-- Merging physical finite LCFS replays agrees, after a finite time,
with the actual sum of their stationary output measures. -/
theorem eventual_merge_agreement (left right : Measure ℝ)
    (hL : LCFSPoissonReplay.Regular left) (hR : LCFSPoissonReplay.Regular right)
    (hfL : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode left).1 (n : ℤ)) atTop atTop)
    (hfR : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode right).1 (n : ℤ)) atTop atTop)
    (firstLeft firstRight : ℤ) : ∃ T : ℝ, 0 ≤ T ∧
      (natMeasure (mergeArrivals (LCFSStationaryTails.replay left firstLeft)
        (LCFSStationaryTails.replay right firstRight))).restrict (Ioi T) =
          (LCFSOnPoissonSource.output left + LCFSOnPoissonSource.output right).restrict (Ioi T) := by
  obtain ⟨s, hs, hLS⟩ := LCFSStationaryTails.eventual_measure_agreement left hL hfL firstLeft
  obtain ⟨t, ht, hRT⟩ := LCFSStationaryTails.eventual_measure_agreement right hR hfR firstRight
  refine ⟨max s t, hs.trans (le_max_left _ _), ?_⟩
  rw [NatMergePoints.points_eq (LCFSStationaryTails.replay_monotone left hL hfL firstLeft)
    (LCFSStationaryTails.replay_monotone right hR hfR firstRight)
    (LCFSStationaryTails.replay_future left hL hfL firstLeft)
    (LCFSStationaryTails.replay_future right hR hfR firstRight), Measure.restrict_add,
    Measure.restrict_add, restrict_later (le_max_left s t) hLS, restrict_later (le_max_right s t) hRT]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_reference_merge {leftRate rightRate totalRate : ℝ≥0}
    (hLeft : 0 < leftRate) (hRight : 0 < rightRate) (hTotal : 0 < totalRate)
    (hLeftLoad : (leftRate : ℝ) < 1) (hRightLoad : (rightRate : ℝ) < 1)
    (left right : Ω → Measure ℝ)
    (hLawLeft : MeasurePreserving left P (EquilibriumExponential.sourceLaw leftRate))
    (hLawRight : MeasurePreserving right P (EquilibriumExponential.sourceLaw rightRate))
    (hLawMerge : MeasurePreserving
      (fun ω => LCFSOnPoissonSource.output (left ω) + LCFSOnPoissonSource.output (right ω))
      P (EquilibriumExponential.sourceLaw totalRate)) :
    ∀ᵐ ω ∂P, ∀ firstLeft firstRight : ℤ,
      TailCoupling.Equivalent
        (mergeArrivals (LCFSStationaryTails.replay (left ω) firstLeft)
          (LCFSStationaryTails.replay (right ω) firstRight))
        (PoissonFutureStream.stream
          (LCFSOnPoissonSource.output (left ω) + LCFSOnPoissonSource.output (right ω))) := by
  have hL := hLawLeft.quasiMeasurePreserving.ae (LCFSPoissonReplay.ae_regular hLeft hLeftLoad)
  have hR := hLawRight.quasiMeasurePreserving.ae (LCFSPoissonReplay.ae_regular hRight hRightLoad)
  have hfL := hLawLeft.quasiMeasurePreserving.ae (LCFSPoissonTails.ae_future hLeft)
  have hfR := hLawRight.quasiMeasurePreserving.ae (LCFSPoissonTails.ae_future hRight)
  have hM := hLawMerge.quasiMeasurePreserving.ae (PoissonFutureStream.ae_equivalent_of_future_eq hTotal)
  filter_upwards [hL, hR, hfL, hfR, hM] with ω hL hR hfL hfR hM
  intro firstLeft firstRight
  obtain ⟨T, hT, hEq⟩ := eventual_merge_agreement (left ω) (right ω) hL hR hfL hfR firstLeft firstRight
  exact hM _ (mergeArrivals_monotone _ _
    (LCFSStationaryTails.replay_monotone _ hL hfL firstLeft)
    (LCFSStationaryTails.replay_monotone _ hR hfR firstRight))
    (NatMergePoints.future (LCFSStationaryTails.replay_monotone _ hL hfL firstLeft)
      (LCFSStationaryTails.replay_monotone _ hR hfR firstRight)
      (LCFSStationaryTails.replay_future _ hL hfL firstLeft)
      (LCFSStationaryTails.replay_future _ hR hfR firstRight)) T hT hEq

open Butterfly RoutedPoissonSourceLaw
variable {d : ℕ}

def leftInput (v : Address d) (sources : LCFSRoutedLayer.Sample (Address d)) : Measure ℝ :=
  RoutedPoissonWindows.input false (sources v)

def rightInput (stage : Fin d) (v : Address d) (sources : LCFSRoutedLayer.Sample (Address d)) : Measure ℝ :=
  RoutedPoissonWindows.input true (sources (flipBit stage v))

theorem port_rate_pos {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (port : Bool) : 0 < portRate rate p port := by
  change (0 : ℝ) < (portRate rate p port : ℝ)
  rw [portRate, PoissonColourCounts.routing_rate]
  cases port
  · exact mul_pos hr (sub_pos.mpr hp')
  · exact mul_pos hr hp

/-- The actual butterfly boundary after converting the first level:
every pair of finite-start LCFS output streams merges into a stream
which couples to the actual next switch's stationary Poisson input.
The Poisson and independence laws are derived from the original sources. -/
theorem butterfly_reference_merge (stage : Fin d) (v : Address d)
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂LCFSRoutedLayer.law (Address d) rate p, ∀ firstLeft firstRight : ℤ,
      TailCoupling.Equivalent
        (mergeArrivals (LCFSStationaryTails.replay (leftInput v sources) firstLeft)
          (LCFSStationaryTails.replay (rightInput stage v sources) firstRight))
        (PoissonFutureStream.stream (ButterflyPoissonMerges.arrivals stage rate p sources v)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have := EquilibriumExponential.sourceLaw_probability rate
  have hPos (port : Bool) := port_rate_pos hr p hp hp' port
  have hEval (w : Address d) : MeasurePreserving
      (fun sources : LCFSRoutedLayer.Sample (Address d) => sources w)
      (LCFSRoutedLayer.law (Address d) rate p) (FirstLevelDepartureStreams.samplingLaw rate p) :=
    measurePreserving_eval_infinitePi _ w
  have hL := (RoutedPoissonSourceLaw.input_preserving hr p false).comp (hEval v)
  have hR := (RoutedPoissonSourceLaw.input_preserving hr p true).comp (hEval (flipBit stage v))
  have hJoint : MeasurePreserving (ButterflyPoissonMerges.arrivals stage rate p)
      (LCFSRoutedLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) :=
    ⟨ButterflyPoissonMerges.measurable_arrivals stage rate p,
      ButterflyPoissonMerges.arrivals_joint_law stage hr p hLoad⟩
  have hM := (measurePreserving_eval_infinitePi
    (fun _ : Address d => EquilibriumExponential.sourceLaw rate) v).comp hJoint
  have hOutputs (sources : LCFSRoutedLayer.Sample (Address d)) :
      ButterflyPoissonMerges.arrivals stage rate p sources v =
        LCFSOnPoissonSource.output (leftInput v sources) +
          LCFSOnPoissonSource.output (rightInput stage v sources) := by
    rw [ButterflyPoissonMerges.arrivals, ButterflyPoissonMerges.merge_eq]
    change LCFSStableSource.output (portRate rate p false) _ +
      LCFSStableSource.output (portRate rate p true) _ = _
    rw [LCFSStableSource.output_pos (ne_of_gt (hPos false)),
      LCFSStableSource.output_pos (ne_of_gt (hPos true))]
    rfl
  have hMerge : MeasurePreserving
      (fun sources => LCFSOnPoissonSource.output (leftInput v sources) +
        LCFSOnPoissonSource.output (rightInput stage v sources))
      (LCFSRoutedLayer.law (Address d) rate p) (EquilibriumExponential.sourceLaw rate) := by
    convert hM using 1
    funext sources
    exact (hOutputs sources).symm
  simpa only [← hOutputs] using ae_reference_merge (hPos false) (hPos true) hr
    (LCFSRoutedSwitch.port_load rate p hLoad false) (LCFSRoutedSwitch.port_load rate p hLoad true)
    (leftInput v) (rightInput stage v) hL hR hMerge
end ButterflyQueues.LCFSMergedTails
