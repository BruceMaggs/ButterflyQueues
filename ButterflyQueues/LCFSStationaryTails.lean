module
public import ButterflyQueues.PoissonFutureStream
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSStationaryTails
open BilateralRenewal FiniteCountingWindows

def replay (μ : Measure ℝ) (first : ℤ) (k : ℕ) : ℝ :=
  LCFSReplayTails.stream (PoissonSourceDecoder.decode μ).1 first k - (PoissonSourceDecoder.decode μ).2

theorem measurable_replay (first : ℤ) (k : ℕ) : Measurable (fun μ => replay μ first k) := by
  unfold replay
  exact ((LCFSReplayTails.measurable_stream first k).comp
    (measurable_fst.comp PoissonSourceDecoder.measurable_decode)).sub
      (measurable_snd.comp PoissonSourceDecoder.measurable_decode)

theorem shift_restrict (μ : Measure ℝ) (clock offset : ℝ) :
    (μ.restrict (Ioi clock)).map (fun t => t + offset) =
      (μ.map (fun t => t + offset)).restrict (Ioi (clock + offset)) := by
  have hm : Measurable (fun t : ℝ => t + offset) := measurable_id.add measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
    Measure.map_apply hm (hs.inter measurableSet_Ioi)]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, add_lt_add_iff_right]

theorem output_shift (μ : Measure ℝ) :
    (LCFSEmptyDepartures.full (anchor (PoissonSourceDecoder.decode μ).1)).map
        (fun t => t + -(PoissonSourceDecoder.decode μ).2) = LCFSOnPoissonSource.output μ := by
  change _ = LCFSCycles.departureProcess (LCFSSourcePaths.records (PoissonSourceDecoder.decode μ))
  unfold LCFSEmptyDepartures.full LCFSCycles.departureProcess LCFSSourcePaths.records
  rw [Measure.map_sum (show Measurable (fun t : ℝ => t + -(PoissonSourceDecoder.decode μ).2) from
    measurable_id.add measurable_const).aemeasurable, Measure.map_sum measurable_snd.aemeasurable]
  simp only [Measure.map_dirac, sub_eq_add_neg]

theorem replay_points (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hFuture : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop)
    (first : ℤ) :
    natMeasure (replay μ first) =
      (LCFSEmptyDepartures.replay (anchor (PoissonSourceDecoder.decode μ).1) first).map
        (fun t => t + -(PoissonSourceDecoder.decode μ).2) := by
  rw [← LCFSReplayTails.points_eq _ hμ.1 hFuture hμ.2.2 first]
  unfold natMeasure replay
  rw [Measure.map_sum (show Measurable (fun t : ℝ => t + -(PoissonSourceDecoder.decode μ).2) from
    measurable_id.add measurable_const).aemeasurable]
  simp only [Measure.map_dirac, sub_eq_add_neg]

theorem replay_monotone (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hFuture : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop)
    (first : ℤ) : Monotone (replay μ first) := by
  intro i j hij
  exact sub_le_sub_right (LCFSReplayTails.monotone _ hμ.1 hFuture hμ.2.2 first hij) _

theorem replay_future (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hFuture : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop)
    (first : ℤ) : Tendsto (replay μ first) atTop atTop := by
  have ht := LCFSReplayTails.future _ hμ.1 hFuture hμ.2.2 first
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b + (PoissonSourceDecoder.decode μ).2))] with n hn
  dsimp only [replay]
  linarith

theorem shift_agreement (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hFuture : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop)
    (first : ℤ) (cut : ℝ)
    (h : (LCFSEmptyDepartures.replay (anchor (PoissonSourceDecoder.decode μ).1) first).restrict (Ioi cut) =
      (LCFSEmptyDepartures.full (anchor (PoissonSourceDecoder.decode μ).1)).restrict (Ioi cut)) :
    (natMeasure (replay μ first)).restrict (Ioi (cut - (PoissonSourceDecoder.decode μ).2)) =
      (LCFSOnPoissonSource.output μ).restrict (Ioi (cut - (PoissonSourceDecoder.decode μ).2)) := by
  have hMap := congrArg (fun ν : Measure ℝ => ν.map (fun t => t + -(PoissonSourceDecoder.decode μ).2)) h
  rw [shift_restrict, shift_restrict, output_shift, ← replay_points μ hμ hFuture first] at hMap
  simpa only [sub_eq_add_neg] using hMap

/-- Every finite-start replay has exactly the same future departure
measure as the stationary queue after a finite nonnegative cutoff. -/
theorem eventual_measure_agreement (μ : Measure ℝ) (hμ : LCFSPoissonReplay.Regular μ)
    (hf : Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop)
    (first : ℤ) : ∃ T : ℝ, 0 ≤ T ∧
      (natMeasure (replay μ first)).restrict (Ioi T) = (LCFSOnPoissonSource.output μ).restrict (Ioi T) := by
  obtain ⟨j, hj⟩ := LCFSStationaryStack.exists_bracket (PoissonSourceDecoder.decode μ).1
    hμ.2.1 hf (PoissonSourceDecoder.decode μ).2
  obtain ⟨root, hRoot, he⟩ := LCFSFutureEmpty.exists_future_empty
    (anchor (PoissonSourceDecoder.decode μ).1) (anchor_monotone _) hμ.2.1 hμ.2.2 (max first (j + 1))
  have hFirst : first ≤ root := (le_max_left _ _).trans hRoot
  have hCut : (PoissonSourceDecoder.decode μ).2 ≤ anchor (PoissonSourceDecoder.decode μ).1 root :=
    hj.2.le.trans (anchor_monotone _ ((le_max_right _ _).trans hRoot))
  exact ⟨anchor (PoissonSourceDecoder.decode μ).1 root - (PoissonSourceDecoder.decode μ).2,
    sub_nonneg.mpr hCut, shift_agreement μ hμ hf first _
      (LCFSEmptyDepartures.restrict_after_empty _ hμ.2.1 root he first hFirst)⟩

/-- Actual empty-start LCFS outputs from every finite arrival index can
be coupled by finite rank shifts to the actual stationary Poisson output.
All source and output law identifications are proved, not premises. -/
theorem ae_reference_tail {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ first : ℤ,
      TailCoupling.Equivalent (replay μ first)
        (PoissonFutureStream.stream (LCFSOnPoissonSource.output μ)) := by
  have hOutput := (LCFSOnPoissonSource.output_preserving hr hRate).quasiMeasurePreserving.ae
    (PoissonFutureStream.ae_equivalent_of_future_eq hr)
  filter_upwards [LCFSPoissonReplay.ae_regular hr hRate, LCFSPoissonTails.ae_future hr, hOutput]
    with μ hμ hf ho
  intro first
  obtain ⟨T, hT, hEq⟩ := eventual_measure_agreement μ hμ hf first
  exact ho (replay μ first) (replay_monotone μ hμ hf first) (replay_future μ hμ hf first) T hT hEq
end ButterflyQueues.LCFSStationaryTails
