module
public import ButterflyQueues.PSSourceWindow
public import ButterflyQueues.PSJointQueue
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSSourcePastReplay
open BilateralRenewal PSServiceDynamics PSArrivalDynamics PSPastReset

def input (T : NNReal) (μ : Measure ℝ) : Measure ℝ :=
  (μ.restrict (Ioc (-(T : ℝ)) 0)).map (fun x => x + (T : ℝ))
def state (T : NNReal) (μ : Measure ℝ) : State := PSFiniteReconstruction.reconstruct T (input T μ)

theorem measurable_input (T : NNReal) : Measurable (input T) := by
  have hRestrict : Measurable (fun μ : Measure ℝ => μ.restrict (Ioc (-(T : ℝ)) 0)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simpa only [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioc)
  exact (Measure.measurable_map _ (measurable_id.add_const _)).comp hRestrict

theorem measurable_state (T : NNReal) : Measurable (state T) :=
  (PSFiniteReconstruction.measurable_reconstruct T).comp (measurable_input T)

theorem reconstruct_source {gaps : Gaps} {left right phase : ℝ} {first : ℤ} {n : ℕ}
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hLeft : PSStationaryState.Bracket gaps left (first - 1))
    (hRight : PSStationaryState.Bracket gaps right (first + n))
    (hReset : ∃ m ≤ n, TwoSidedFifo.waiting (anchor gaps) (first + m) = 0) :
    PSFiniteReconstruction.reconstruct (right - left).toNNReal
      (((BilateralRenewal.state (gaps, phase)).restrict (Ioc (left - phase) (right - phase))).map
        (fun x => x + phase - left)) = PSStationaryState.current gaps right := by
  have hFirst : left < anchor gaps first := by simpa only [sub_add_cancel] using hLeft.2
  have hm : Monotone (fun k : ℕ => anchor gaps (first + k) - left) := by
    intro i j hij
    apply sub_le_sub_right
    apply anchor_monotone gaps
    omega
  have hp (k : ℕ) : 0 ≤ anchor gaps (first + k) - left := by
    have h := anchor_monotone gaps (show first ≤ first + (k : ℤ) by omega)
    linarith
  rw [PSSourceWindow.shifted_source hLeft hRight]
  rw [PSIndexedReplay.reconstruct_real_epochs _ hm hp n (right - left) (by linarith [hRight.1])]
  have hGap : (fun k : ℕ => (anchor gaps (first + ((k + 1 : ℕ) : ℤ)) - left -
      (anchor gaps (first + k) - left)).toNNReal) = gapsFrom (anchor gaps) first := by
    funext k
    unfold gapsFrom
    congr 1
    rw [show first + ((k + 1 : ℕ) : ℤ) = first + (k : ℤ) + 1 by omega]
    ring
  rw [hGap, PSRunCoupling.run_from_before_empty _ (anchor_monotone gaps) hStable first n hReset,
    PSStationaryState.current_eq hRight]
  congr 2
  ring
theorem eventually_source (gaps : Gaps)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop) (phase : ℝ) :
    ∀ᶠ n : ℕ in atTop, state (n : NNReal) (BilateralRenewal.state (gaps, phase)) =
      PSStationaryState.current gaps phase := by
  obtain ⟨i, hi⟩ := PSStationaryState.exists_bracket gaps hStable hFuture phase
  let j : ℤ := i - (distance (anchor gaps) i : ℤ)
  have hj : TwoSidedFifo.waiting (anchor gaps) j = 0 := distance_spec _ hStable i
  obtain ⟨N, hN⟩ := exists_nat_gt (phase - anchor gaps j)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hEarly : phase - (n : ℝ) < anchor gaps j := by linarith
  obtain ⟨k, hk⟩ := PSStationaryState.exists_bracket gaps hStable hFuture (phase - n)
  have hkj : k < j := by
    by_contra hNot
    have h := anchor_monotone gaps (show j ≤ k by omega)
    have hL := hk.1
    linarith
  let first : ℤ := k + 1
  let count : ℕ := (i - first).toNat
  have hjLe : j ≤ i := by dsimp [j]; omega
  have hEnd : first + (count : ℤ) = i := by dsimp [count, first]; omega
  have hLeft : PSStationaryState.Bracket gaps (phase - n) (first - 1) := by
    simpa only [first, add_sub_cancel_right] using hk
  have hRight : PSStationaryState.Bracket gaps phase (first + count) := by rwa [hEnd]
  have hReset : ∃ m ≤ count, TwoSidedFifo.waiting (anchor gaps) (first + m) = 0 := by
    refine ⟨(j - first).toNat, ?_, ?_⟩
    · dsimp [count, first]
      omega
    · have he : first + ((j - first).toNat : ℤ) = j := by dsimp [first]; omega
      rwa [he]
  have he := reconstruct_source (phase := phase) hStable hLeft hRight hReset
  have hLength : phase - (phase - (n : ℝ)) = (n : ℝ) := by ring
  have hL : phase - (n : ℝ) - phase = -(n : ℝ) := by ring
  have hShift : (fun x : ℝ => x + phase - (phase - (n : ℝ))) = (fun x => x + (n : ℝ)) := by
    funext x
    ring
  rw [hLength, hL, sub_self, hShift] at he
  simpa only [state, input, Real.toNNReal_natCast, NNReal.coe_natCast] using he
theorem sampling_reconstruction {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ᶠ n : ℕ in atTop,
      state (n : NNReal) (BilateralRenewal.state pair) = PSStationaryState.current pair.1 pair.2 := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.clock_ae_regular hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ENNReal)
  filter_upwards [hScaled, PSStationaryState.ae_sampling_stable hr hRate] with pair hc hs
  exact eventually_source pair.1 hs hc.2.1 pair.2

theorem source_reconstruction {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ᶠ n : ℕ in atTop,
      state (n : NNReal) μ = PSJointQueue.stateFromInput 0 μ := by
  have h := (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae
    (sampling_reconstruction hr hRate)
  filter_upwards [h, PoissonSourceDecoder.state_decode_ae hr] with μ hμ hInput
  filter_upwards [hμ] with n hn
  rw [hInput] at hn
  simpa only [PSJointQueue.stateFromInput, add_zero] using hn

theorem path_reconstruction {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ path ∂PSCycles.pathLaw rate, ∀ᶠ n : ℕ in atTop,
      state (n : NNReal) (LCFSCycles.arrivalProcess path) = PSJointQueue.pathState 0 path :=
  (PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae (source_reconstruction hr hRate)
end ButterflyQueues.PSSourcePastReplay