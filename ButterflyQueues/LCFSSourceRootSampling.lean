module
public import ButterflyQueues.IndependentCycleSampling
public import ButterflyQueues.StationaryRootSampling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSSourceRootSampling
open LCFSEventIteration LCFSBusyRegeneration LCFSInfiniteRegeneration BilateralRenewal

/-- A coordinate is independent of the complete strict future iid array. -/
theorem eval_future_independent {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    IndepFun (fun array : ℤ → E => array 0)
      (fun array : ℤ → E => fun n : ℕ => array ((n : ℤ) + 1))
      (Measure.infinitePi (fun _ : ℤ => μ)) := by
  have hAll : iIndepFun (fun i : ℤ => fun array : ℤ → E => array i)
      (Measure.infinitePi (fun _ : ℤ => μ)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hGroups := hAll.indepFun_set {i : ℤ | i = 0} {i : ℤ | i ≠ 0}
    (Set.disjoint_left.mpr (fun _ hi hj => hj hi)) (fun i => measurable_pi_apply i)
  exact hGroups.comp
    (measurable_pi_apply (⟨0, rfl⟩ : {i : ℤ // i = 0}))
    (measurable_pi_iff.mpr (fun n : ℕ =>
      measurable_pi_apply (⟨(n : ℤ) + 1, by omega⟩ : {i : ℤ // i ≠ 0})))

def futureGaps (gaps : Gaps) : Tail := fun n => (gaps ((n : ℤ) + 1) : ℝ)

theorem measurable_futureGaps : Measurable futureGaps :=
  measurable_pi_iff.mpr (fun n => measurable_coe_nnreal_real.comp (measurable_pi_apply _))

theorem futureGaps_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving futureGaps (EquilibriumExponential.gapProcessLaw rate) (tailLaw (rate : ℝ)) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have hSelect : MeasurePreserving (fun gaps : Gaps => fun n : ℕ => gaps ((n : ℤ) + 1))
      (EquilibriumExponential.gapProcessLaw rate)
      (Measure.infinitePi (fun _ : ℕ => EquilibriumExponential.gapMeasure rate)) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j h => by omega)⟩
  have hReal : MeasurePreserving (fun array : ℕ → ℝ≥0 => fun n => (array n : ℝ))
      (Measure.infinitePi (fun _ : ℕ => EquilibriumExponential.gapMeasure rate)) (tailLaw (rate : ℝ)) := by
    refine ⟨measurable_pi_iff.mpr (fun n => measurable_coe_nnreal_real.comp (measurable_pi_apply n)), ?_⟩
    unfold tailLaw
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_coe_nnreal_real)]
    simp_rw [EquilibriumExponential.gapMeasure_map_coe hr]
  exact hReal.comp hSelect

theorem roof_future_independent {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun roof futureGaps (EquilibriumExponential.gapProcessLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  exact (eval_future_independent (EquilibriumExponential.gapMeasure rate)).comp
    measurable_coe_nnreal_real
    (measurable_pi_iff.mpr (fun n => measurable_coe_nnreal_real.comp (measurable_pi_apply n)))

/-- In the actual stationary arrival/phase sample, all gaps strictly after
the next arrival are still fresh iid exponentials. The length-biased gap
containing the observation origin does not bias these innovations. -/
theorem stationary_futureGaps_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving (fun pair : Gaps × ℝ => futureGaps pair.1)
      (PoissonOriginCalibration.samplingLaw rate) (tailLaw (rate : ℝ)) := by
  have := EquilibriumExponential.gapProcess_probability hr
  have hMass : (rate : ℝ≥0∞) *
      (∫⁻ gaps, ENNReal.ofReal (roof gaps) ∂EquilibriumExponential.gapProcessLaw rate) = 1 := by
    rw [EquilibriumExponential.roof_lintegral hr, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
      mul_inv_cancel₀ (show (rate : ℝ) ≠ 0 from ne_of_gt hr), ENNReal.ofReal_one]
  have h := IndependentCycleSampling.future_preserving
    (EquilibriumExponential.gapProcessLaw rate) roof measurable_roof rate hMass
    futureGaps measurable_futureGaps (roof_future_independent hr)
  rw [(futureGaps_preserving hr).map_eq] at h
  simpa only [CycleReversal.law, CycleReversal.interior_restrict_eq _ _ measurable_roof,
    PoissonOriginCalibration.samplingLaw] using h

def nextRootCycles (pair : Gaps × ℝ) : ℕ → Block :=
  cycles (unitFromTail (futureGaps pair.1))

/-- The stationary source, viewed from its next arrival, has exactly the
same complete iid future block law as the source started at a unit root. -/
theorem nextRootCycles_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving nextRootCycles (PoissonOriginCalibration.samplingLaw rate)
      (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))) :=
  (cycles_preserving hr hRate).comp
    ((unitFromTail_preserving (show (0 : ℝ) < rate from hr)).comp
      (stationary_futureGaps_preserving hr))

end ButterflyQueues.LCFSSourceRootSampling
