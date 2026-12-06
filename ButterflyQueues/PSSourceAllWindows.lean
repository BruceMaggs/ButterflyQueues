module
public import ButterflyQueues.PSSourcePastReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSSourceAllWindows
open BilateralRenewal PSServiceDynamics PSArrivalDynamics PSPastReset
open PSSourcePastReplay

theorem source_windows (gaps : Gaps)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop) (phase : ℝ) :
    ∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
      PSSourcePastReplay.state T (BilateralRenewal.state (gaps, phase)) = PSStationaryState.current gaps phase := by
  obtain ⟨i, hi⟩ := PSStationaryState.exists_bracket gaps hStable hFuture phase
  let j : ℤ := i - (distance (anchor gaps) i : ℤ)
  have hj : TwoSidedFifo.waiting (anchor gaps) j = 0 := distance_spec _ hStable i
  obtain ⟨N, hN⟩ := exists_nat_gt (phase - anchor gaps j)
  refine ⟨N, ?_⟩
  intro T hn
  have hNN : (N : ℝ) ≤ T := by exact_mod_cast hn
  have hEarly : phase - (T : ℝ) < anchor gaps j := by linarith
  obtain ⟨k, hk⟩ := PSStationaryState.exists_bracket gaps hStable hFuture (phase - T)
  have hkj : k < j := by
    by_contra hNot
    have h := anchor_monotone gaps (show j ≤ k by omega)
    have hL := hk.1
    linarith
  let first : ℤ := k + 1
  let count : ℕ := (i - first).toNat
  have hjLe : j ≤ i := by dsimp [j]; omega
  have hEnd : first + (count : ℤ) = i := by dsimp [count, first]; omega
  have hLeft : PSStationaryState.Bracket gaps (phase - T) (first - 1) := by
    simpa only [first, add_sub_cancel_right] using hk
  have hRight : PSStationaryState.Bracket gaps phase (first + count) := by rwa [hEnd]
  have hReset : ∃ m ≤ count, TwoSidedFifo.waiting (anchor gaps) (first + m) = 0 := by
    refine ⟨(j - first).toNat, ?_, ?_⟩
    · dsimp [count, first]
      omega
    · have he : first + ((j - first).toNat : ℤ) = j := by dsimp [first]; omega
      rwa [he]
  have he := reconstruct_source (phase := phase) hStable hLeft hRight hReset
  have hLength : phase - (phase - (T : ℝ)) = (T : ℝ) := by ring
  have hL : phase - (T : ℝ) - phase = -(T : ℝ) := by ring
  have hShift : (fun x : ℝ => x + phase - (phase - (T : ℝ))) = (fun x => x + (T : ℝ)) := by
    funext x
    ring
  rw [hLength, hL, sub_self, hShift] at he
  simpa only [PSSourcePastReplay.state, input, Real.toNNReal_coe] using he
theorem sampling_windows {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
      PSSourcePastReplay.state T (BilateralRenewal.state pair) = PSStationaryState.current pair.1 pair.2 := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.clock_ae_regular hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ENNReal)
  filter_upwards [hScaled, PSStationaryState.ae_sampling_stable hr hRate] with pair hc hs
  exact source_windows pair.1 hs hc.2.1 pair.2

theorem source_reconstruction {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
      PSSourcePastReplay.state T μ = PSJointQueue.stateFromInput 0 μ := by
  have h := (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae (sampling_windows hr hRate)
  filter_upwards [h, PoissonSourceDecoder.state_decode_ae hr] with μ hμ hInput
  obtain ⟨N, hN⟩ := hμ
  refine ⟨N, ?_⟩
  intro T hT
  have he := hN T hT
  rw [hInput] at he
  simpa only [PSJointQueue.stateFromInput, add_zero] using he

theorem arrival_reverse (path : Measure (ℝ × ℝ)) :
    LCFSCycles.arrivalProcess (LCFSCycles.reversePath path) =
      PoissonDeparture.reflect (LCFSCycles.departureProcess path) := by
  rw [LCFSCycles.reverse_swaps, PoissonDeparture.reflect_reflect]

theorem path_windows {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ path ∂PSCycles.pathLaw rate,
      (∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
        PSSourcePastReplay.state T (LCFSCycles.arrivalProcess path) = PSJointQueue.pathState 0 path) ∧
      (∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
        PSSourcePastReplay.state T (PoissonDeparture.reflect (LCFSCycles.departureProcess path)) =
          PSJointQueue.pathState 0 (LCFSCycles.reversePath path)) := by
  have hOriginal : ∀ᵐ path ∂PSCycles.pathLaw rate, ∃ N : ℕ, ∀ T : NNReal, (N : NNReal) ≤ T →
      PSSourcePastReplay.state T (LCFSCycles.arrivalProcess path) = PSJointQueue.pathState 0 path :=
    (PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae (source_reconstruction hr hRate)
  have hReverse := (PSCycles.pathLaw_reverse_preserving hr hRate).quasiMeasurePreserving.ae hOriginal
  filter_upwards [hOriginal, hReverse] with path hp hr
  refine ⟨hp, ?_⟩
  simpa only [arrival_reverse] using hr
end ButterflyQueues.PSSourceAllWindows