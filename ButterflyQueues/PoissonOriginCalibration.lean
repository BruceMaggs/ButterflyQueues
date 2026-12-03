module
public import ButterflyQueues.ExponentialOrigin

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace ButterflyQueues.PoissonOriginCalibration

/-- The explicit gap/phase sampling probability underlying the stationary
point-process law. This retains the data needed to analyze the origin gap. -/
noncomputable def samplingLaw (rate : ℝ≥0) : Measure (BilateralRenewal.Gaps × ℝ) :=
  (rate : ℝ≥0∞) • ((EquilibriumExponential.gapProcessLaw rate).prod volume).restrict
    (CycleStationarity.strip (fun _ => 0) BilateralRenewal.roof)

theorem samplingLaw_map_state {rate : ℝ≥0} (hr : 0 < rate) :
    (samplingLaw rate).map BilateralRenewal.state = EquilibriumExponential.sourceLaw rate := by
  rw [samplingLaw, Measure.map_smul _ BilateralRenewal.measurable_state.aemeasurable,
    EquilibriumExponential.sourceLaw, ite_eq_right (ne_of_gt hr)]
  rfl

theorem samplingLaw_probability {rate : ℝ≥0} (hr : 0 < rate) :
    IsProbabilityMeasure (samplingLaw rate) := by
  have hMap : IsProbabilityMeasure ((samplingLaw rate).map BilateralRenewal.state) := by
    rw [samplingLaw_map_state hr]
    exact EquilibriumExponential.sourceLaw_probability rate
  exact Measure.isProbabilityMeasure_of_map BilateralRenewal.measurable_state.aemeasurable

def observe (pair : BilateralRenewal.Gaps × ℝ) : ℝ × ℝ :=
  (BilateralRenewal.roof pair.1, pair.2)

theorem measurable_observe : Measurable observe :=
  (BilateralRenewal.measurable_roof.comp measurable_fst).prodMk measurable_snd

theorem gapAge_distribution {rate : ℝ≥0} (hr : 0 < rate) :
    (samplingLaw rate).map observe = ExponentialOrigin.gapAgeLaw (rate : ℝ) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  have hLaw := (QueueInput.observable_law (EquilibriumExponential.gapMeasure rate)
    ((↑) : ℝ≥0 → ℝ) measurable_coe_nnreal_real 0).trans
      (EquilibriumExponential.gapMeasure_coe_law hr)
  have hRoof : MeasurePreserving BilateralRenewal.roof
      (EquilibriumExponential.gapProcessLaw rate) (expMeasure (rate : ℝ)) :=
    ⟨BilateralRenewal.measurable_roof, by
      have hMap := hLaw.map_eq
      rw [Measure.map_id] at hMap
      change (EquilibriumExponential.gapProcessLaw rate).map BilateralRenewal.roof =
        expMeasure (rate : ℝ) at hMap
      exact hMap⟩
  have hObserve := hRoof.prod (MeasurePreserving.id (volume : Measure ℝ))
  change MeasurePreserving observe
    ((EquilibriumExponential.gapProcessLaw rate).prod volume)
    ((expMeasure (rate : ℝ)).prod volume) at hObserve
  have hSet : observe ⁻¹' ExponentialOrigin.cycleRegion =
      CycleStationarity.strip (fun _ => 0) BilateralRenewal.roof := by
    ext pair
    rfl
  have hRestricted := hObserve.restrict_preimage ExponentialOrigin.measurableSet_cycleRegion
  rw [hSet] at hRestricted
  rw [samplingLaw, Measure.map_smul _ measurable_observe.aemeasurable, hRestricted.map_eq,
    ExponentialOrigin.gapAgeLaw_eq_cycle (show 0 < (rate : ℝ) from hr),
    ENNReal.ofReal_coe_nnreal]

def ageResidual (pair : BilateralRenewal.Gaps × ℝ) : ℝ × ℝ :=
  (pair.2, BilateralRenewal.roof pair.1 - pair.2)

theorem measurable_ageResidual : Measurable ageResidual :=
  measurable_snd.prodMk ((BilateralRenewal.measurable_roof.comp measurable_fst).sub measurable_snd)

/-- At the actual equilibrium observation origin, age and residual are
independent exponential variables with the source rate. -/
theorem ageResidual_distribution {rate : ℝ≥0} (hr : 0 < rate) :
    (samplingLaw rate).map ageResidual = (expMeasure (rate : ℝ)).prod (expMeasure (rate : ℝ)) := by
  have hFunction : ageResidual = ExponentialOrigin.split ∘ observe := by rfl
  rw [hFunction, ← Measure.map_map ExponentialOrigin.measurable_split measurable_observe,
    gapAge_distribution hr]
  exact ExponentialOrigin.gapAgeLaw_split (rate := (rate : ℝ)) hr

end ButterflyQueues.PoissonOriginCalibration
