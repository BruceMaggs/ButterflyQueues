module
public import ButterflyQueues.LCFSEmptyDepartures
public import ButterflyQueues.LCFSOnPoissonSource
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSPoissonReplay
open BilateralRenewal LCFSResidualStack

def Regular (μ : Measure ℝ) : Prop :=
  let pair := PoissonSourceDecoder.decode μ
  (∀ i, 0 < (pair.1 i : ℝ)) ∧
    TwoSidedFifo.BackwardStable (anchor pair.1) ∧
      ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor pair.1) i k

/-- All replay hypotheses hold for the decoder of the supplied Poisson
measure itself, under just the positive stable queue-rate condition. -/
theorem ae_regular {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, Regular μ := by
  have hGood : ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate,
      (∀ i, 0 < (gaps i : ℝ)) ∧ ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k := by
    filter_upwards [EquilibriumExponential.gaps_ae_positive hr,
      LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hp hc
    exact ⟨hp, hc⟩
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae hGood
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  have hSample : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      (∀ i, 0 < (pair.1 i : ℝ)) ∧ TwoSidedFifo.BackwardStable (anchor pair.1) ∧
        ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor pair.1) i k := by
    filter_upwards [hScaled, LCFSStationaryStack.ae_sampling_stable hr hRate] with pair hg hs
    exact ⟨hg.1, hs, hg.2⟩
  exact (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae hSample

/-- Restore the decoder's phase to the actual outgoing source measure. -/
theorem output_uncenter (μ : Measure ℝ) :
    (LCFSOnPoissonSource.output μ).map (fun t => t + (PoissonSourceDecoder.decode μ).2) =
      LCFSEmptyDepartures.full (anchor (PoissonSourceDecoder.decode μ).1) := by
  change (LCFSCycles.departureProcess (LCFSSourcePaths.records (PoissonSourceDecoder.decode μ))).map _ = _
  unfold LCFSCycles.departureProcess LCFSSourcePaths.records LCFSEmptyDepartures.full
  rw [Measure.map_sum measurable_snd.aemeasurable,
    Measure.map_sum (show Measurable (fun t : ℝ => t + (PoissonSourceDecoder.decode μ).2) from
      measurable_id.add measurable_const).aemeasurable]
  simp only [Measure.map_dirac, sub_add_cancel]

/-- The concrete input-driven stationary queue is coupled to empty-window
replay for all future real observations, with a single finite past cutoff. -/
theorem ae_state_agreement {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ i : ℤ,
      ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first < root → ∀ t : ℝ,
        anchor (PoissonSourceDecoder.decode μ).1 i ≤ t + (PoissonSourceDecoder.decode μ).2 →
        ∀ j : ℤ, LCFSStationaryStack.Bracket (PoissonSourceDecoder.decode μ).1
          (t + (PoissonSourceDecoder.decode μ).2) j →
        ConcreteLCFSNode.state t (LCFSOnPoissonSource.realize μ) =
          serve (Real.toNNReal (t + (PoissonSourceDecoder.decode μ).2 -
            anchor (PoissonSourceDecoder.decode μ).1 j))
            (run [1] (LCFSPastReset.gapsFrom (anchor (PoissonSourceDecoder.decode μ).1) first)
              (j - first).toNat) := by
  filter_upwards [ae_regular hr hRate] with μ hμ
  intro i
  obtain ⟨root, hRoot, hFuture⟩ := LCFSEmptyWindow.eventually_current
    (PoissonSourceDecoder.decode μ).1 hμ.2.1 i
  refine ⟨root, hRoot, ?_⟩
  intro first hFirst t ht j hBracket
  have h := hFuture first hFirst (t + (PoissonSourceDecoder.decode μ).2) ht j hBracket
  change LCFSStationaryStack.current (PoissonSourceDecoder.decode μ).1
    ((PoissonSourceDecoder.decode μ).2 + t) = _
  simpa only [add_comm (PoissonSourceDecoder.decode μ).2 t] using h

/-- The actual Poisson-output queue, not an independent output copy,
agrees with all sufficiently early empty-start departure replays. -/
theorem ae_departure_agreement {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ i : ℤ,
      ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first ≤ root →
        (LCFSEmptyDepartures.replay (anchor (PoissonSourceDecoder.decode μ).1) first).restrict
            (Ioi (anchor (PoissonSourceDecoder.decode μ).1 i)) =
          ((LCFSOnPoissonSource.output μ).map (fun t => t + (PoissonSourceDecoder.decode μ).2)).restrict
            (Ioi (anchor (PoissonSourceDecoder.decode μ).1 i)) := by
  filter_upwards [ae_regular hr hRate] with μ hμ
  intro i
  rw [output_uncenter]
  exact LCFSEmptyDepartures.eventually_departures _ (anchor_monotone _) hμ.2.1 i
end ButterflyQueues.LCFSPoissonReplay
