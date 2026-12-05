module
public import ButterflyQueues.LCFSReplayTails
public import ButterflyQueues.LCFSPoissonReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSPoissonTails
open BilateralRenewal

theorem ae_future {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      Tendsto (fun n : ℕ => anchor (PoissonSourceDecoder.decode μ).1 (n : ℤ)) atTop atTop := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.clock_ae_regular hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  have hSample : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      Tendsto (fun n : ℕ => anchor pair.1 (n : ℤ)) atTop atTop :=
    hScaled.mono (fun pair hp => hp.2.1)
  exact (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae hSample

/-- The concrete source's finite chronological output windows satisfy
the downstream tail-coupling interface, with no regularity assumptions
left to the application. -/
theorem ae_equivalent {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ i : ℤ,
      ∃ root : ℤ, root ≤ i ∧ ∀ first second : ℤ, first ≤ root → second ≤ root →
        TailCoupling.Equivalent (LCFSReplayTails.stream (PoissonSourceDecoder.decode μ).1 first)
          (LCFSReplayTails.stream (PoissonSourceDecoder.decode μ).1 second) := by
  filter_upwards [LCFSPoissonReplay.ae_regular hr hRate, ae_future hr] with μ hμ hf
  exact LCFSReplayTails.eventually_equivalent _ hμ.1 hf hμ.2.1 hμ.2.2

/-- Physical FIFO versus LCFS comparison on every finite truncation
of the supplied stationary Poisson input. The common clock shift makes
its first arrival nonnegative, as required by the empty FIFO recursion. -/
theorem ae_fifo_comparison {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ first : ℤ, ∀ offset : ℝ,
      0 ≤ anchor (PoissonSourceDecoder.decode μ).1 first - (PoissonSourceDecoder.decode μ).2 + offset →
      ∀ k : ℕ,
        fifoDepartureTime
          (fun n : ℕ => ((anchor (PoissonSourceDecoder.decode μ).1 (first + (n : ℤ)) -
            (PoissonSourceDecoder.decode μ).2 + offset : ℝ) : ArrivalTime)) k ≤
          ((LCFSReplayTails.stream (PoissonSourceDecoder.decode μ).1 first k -
            (PoissonSourceDecoder.decode μ).2 + offset : ℝ) : ArrivalTime) := by
  filter_upwards [LCFSPoissonReplay.ae_regular hr hRate, ae_future hr] with μ hμ hf
  intro first offset hOffset k
  let gaps := (PoissonSourceDecoder.decode μ).1
  let phase := (PoissonSourceDecoder.decode μ).2
  have hPos : ∀ i, 0 < (LCFSRebase.rebase gaps first i : ℝ) := fun i => hμ.1 (i + first)
  have hF := LCFSRebase.future gaps hf first
  have hC := LCFSRebase.clears gaps hμ.2.2 first
  have h := LCFSEmptyExtension.fifo_le_shifted_departure (LCFSRebase.rebase gaps first)
    hPos hF hC (anchor gaps first - phase + offset) hOffset k
  rw [← LCFSOrderedOutput.coe_time _ hPos hF hC k, ← WithTop.coe_add] at h
  have hInput : (fun n : ℕ => (anchor (LCFSRebase.rebase gaps first) (n : ℤ) : ArrivalTime) +
      ((anchor gaps first - phase + offset : ℝ) : ArrivalTime)) =
      (fun n : ℕ => ((anchor gaps (first + (n : ℤ)) - phase + offset : ℝ) : ArrivalTime)) := by
    funext n
    rw [← WithTop.coe_add]
    apply congrArg (fun t : ℝ => (t : ArrivalTime))
    rw [LCFSRebase.anchor_eq]
    dsimp only
    rw [add_comm (n : ℤ) first]
    ring
  rw [hInput] at h
  convert h using 1
  congr 1
  dsimp only [LCFSReplayTails.stream, gaps, phase]
  ring
end ButterflyQueues.LCFSPoissonTails
