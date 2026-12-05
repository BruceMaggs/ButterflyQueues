module
public import ButterflyQueues.LCFSPhysicalPopulation
import all ButterflyQueues.LCFSQuasiReversibility
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSPopulationMean
open BilateralRenewal LCFSStationaryPackets

theorem population_ae {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      ((LCFSStationaryStack.current pair.1 pair.2).length : ℝ≥0∞) =
        LittleLaw.packetSum LittleLaw.presentAtZero (packets pair) := by
  have hGood : ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate,
      (∀ i, 0 < (gaps i : ℝ)) ∧
      Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop ∧
      (∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) := by
    filter_upwards [EquilibriumExponential.gaps_ae_positive hr,
      EquilibriumExponential.clock_ae_regular hr, LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hp hc hb
    exact ⟨hp, hc.2.1, hb⟩
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae hGood
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  filter_upwards [hScaled, LCFSStationaryStack.ae_sampling_stable hr hRate,
    LCFSStationaryStack.ae_finite_past_representation hr hRate] with pair hg hs hb
  obtain ⟨i, hBracket, _⟩ := hb 0
  simp only [add_zero] at hBracket
  exact LCFSPhysicalPopulation.population_at_bracket pair.1 hg.1 hg.2.1 hs hg.2.2 pair.2 i hBracket

/-- Exact mean of the physical residual-stack population under the
original stationary source sample, including the job in service. -/
theorem sampling_population_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫⁻ pair, ((LCFSStationaryStack.current pair.1 pair.2).length : ℝ≥0∞)
      ∂PoissonOriginCalibration.samplingLaw rate) = ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  calc
    _ = ∫⁻ pair, LittleLaw.packetSum LittleLaw.presentAtZero (packets pair)
        ∂PoissonOriginCalibration.samplingLaw rate := lintegral_congr_ae (population_ae hr hRate)
    _ = _ := LCFSPalmLaw.occupation_mean hr hRate

theorem joint_population_lintegral {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫⁻ observation, ((ConcreteLCFSNode.state 0 observation).length : ℝ≥0∞)
      ∂LCFSSourcePaths.jointLaw rate) = ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have hm : Measurable (fun observation : LCFSSourcePaths.JointObservation =>
      ((ConcreteLCFSNode.state 0 observation).length : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (FiniteListSpace.measurable_length.comp (ConcreteLCFSNode.measurable_state 0))
  unfold LCFSSourcePaths.jointLaw
  rw [lintegral_map hm LCFSSourcePaths.measurable_jointObserve]
  simpa only [LCFSSourcePaths.jointObserve, ConcreteLCFSNode.state, LCFSStationaryStack.observe, add_zero]
    using sampling_population_mean hr hRate

theorem joint_population_integrable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable (fun observation => ((ConcreteLCFSNode.state 0 observation).length : ℝ)) (LCFSSourcePaths.jointLaw rate) := by
  have hm : Measurable (fun observation : LCFSSourcePaths.JointObservation =>
      ((ConcreteLCFSNode.state 0 observation).length : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (FiniteListSpace.measurable_length.comp (ConcreteLCFSNode.measurable_state 0))
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun observation => Nat.cast_nonneg (ConcreteLCFSNode.state 0 observation).length))).2 ?_⟩
  simp only [ENNReal.ofReal_natCast]
  rw [joint_population_lintegral hr hRate]
  exact ENNReal.ofReal_lt_top

theorem joint_population_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ observation, ((ConcreteLCFSNode.state 0 observation).length : ℝ) ∂LCFSSourcePaths.jointLaw rate) =
      (rate : ℝ) / (1 - (rate : ℝ)) := by
  have ho := ofReal_integral_eq_lintegral_ofReal (joint_population_integrable hr hRate)
    (Filter.Eventually.of_forall (fun observation => Nat.cast_nonneg (ConcreteLCFSNode.state 0 observation).length))
  simp only [ENNReal.ofReal_natCast] at ho
  rw [joint_population_lintegral hr hRate] at ho
  have h := congrArg ENNReal.toReal ho
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun observation => Nat.cast_nonneg (ConcreteLCFSNode.state 0 observation).length)),
    ENNReal.toReal_ofReal (div_nonneg (NNReal.coe_nonneg rate) (sub_pos.mpr hRate).le)] at h
  exact h

/-- The concrete certified LCFS queue now has its actual finite mean
population bound, in the reusable discipline-independent node interface. -/
theorem meanBound {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.MeanBound (LCFSQuasiReversibility.certified rate hr hRate).toQueue
      ((rate : ℝ) / (1 - (rate : ℝ))) := by
  refine ⟨joint_population_integrable hr hRate, ?_⟩
  exact (joint_population_mean hr hRate).le

theorem zero_meanBound : QuasiReversibleNode.MeanBound LCFSQuasiReversibility.certifiedZero.toQueue 0 := by
  constructor
  · simp only [LCFSQuasiReversibility.certifiedZero, LCFSQuasiReversibility.zeroQueue, List.length_nil, Nat.cast_zero]
    change Integrable (fun _ : Unit => (0 : ℝ)) (Measure.dirac ())
    exact integrable_const 0
  · simp only [LCFSQuasiReversibility.certifiedZero, LCFSQuasiReversibility.zeroQueue, List.length_nil, Nat.cast_zero]
    change (∫ _ : Unit, (0 : ℝ) ∂Measure.dirac ()) ≤ 0
    simp

/-- The reusable LCFS-PR node mean bound covers every stable nonnegative
rate, with the genuine empty probability model at zero. -/
theorem meanBoundStable (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.MeanBound (LCFSQuasiReversibility.certifiedStable rate hRate).toQueue
      ((rate : ℝ) / (1 - (rate : ℝ))) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    simpa [LCFSQuasiReversibility.certifiedStable] using zero_meanBound
  · simpa only [LCFSQuasiReversibility.certifiedStable, dite_eq_right hz] using
      (meanBound (pos_iff_ne_zero.mpr hz) hRate)
end ButterflyQueues.LCFSPopulationMean
