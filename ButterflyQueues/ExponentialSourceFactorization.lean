module
public import ButterflyQueues.IIDSplit
public import ButterflyQueues.PoissonOriginCalibration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal

namespace ButterflyQueues.ExponentialSourceFactorization

abbrev Rest := IIDSplit.NonzeroIndex → ℝ≥0

def observe (pair : BilateralRenewal.Gaps × ℝ) : Rest × (ℝ × ℝ) :=
  (IIDSplit.rest pair.1, (BilateralRenewal.roof pair.1, pair.2))

theorem measurable_observe : Measurable observe := by
  exact (IIDSplit.measurable_rest.comp measurable_fst).prodMk
    ((BilateralRenewal.measurable_roof.comp measurable_fst).prodMk measurable_snd)

theorem observe_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving observe
      ((EquilibriumExponential.gapProcessLaw rate).prod (volume : Measure ℝ))
      ((IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        ((expMeasure (rate : ℝ)).prod volume)) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := isProbabilityMeasure_expMeasure (show 0 < (rate : ℝ) from hr)
  have hRest : IsProbabilityMeasure (IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)) :=
    by
    unfold IIDSplit.restLaw
    infer_instance
  have hCoe : MeasurePreserving ((↑) : ℝ≥0 → ℝ)
      (EquilibriumExponential.gapMeasure rate) (expMeasure (rate : ℝ)) :=
    ⟨measurable_coe_nnreal_real, EquilibriumExponential.gapMeasure_map_coe hr⟩
  have hSplit := IIDSplit.split_preserving (EquilibriumExponential.gapMeasure rate)
  have hSwap := Measure.measurePreserving_swap
    (μ := EquilibriumExponential.gapMeasure rate)
    (ν := IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate))
  have hPair := ((MeasurePreserving.id
    (IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate))).prod hCoe).comp (hSwap.comp hSplit)
  have hFull := (measurePreserving_prodAssoc
    (IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)) (expMeasure (rate : ℝ))
    (volume : Measure ℝ)).comp (hPair.prod (MeasurePreserving.id (volume : Measure ℝ)))
  change MeasurePreserving observe
      ((EquilibriumExponential.gapProcessLaw rate).prod (volume : Measure ℝ))
      ((IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        ((expMeasure (rate : ℝ)).prod volume)) at hFull
  exact hFull

theorem gapAge_rest_distribution {rate : ℝ≥0} (hr : 0 < rate) :
    (PoissonOriginCalibration.samplingLaw rate).map observe =
      (IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        (ExponentialOrigin.gapAgeLaw (rate : ℝ)) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := isProbabilityMeasure_expMeasure (show 0 < (rate : ℝ) from hr)
  have hRest : IsProbabilityMeasure (IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)) :=
    by
    unfold IIDSplit.restLaw
    infer_instance
  have hObserve := observe_preserving hr
  have hSet : observe ⁻¹' (Set.univ ×ˢ ExponentialOrigin.cycleRegion) =
      CycleStationarity.strip (fun _ => 0) BilateralRenewal.roof := by
    ext pair
    simp [observe, ExponentialOrigin.cycleRegion, CycleStationarity.strip]
  have hRestricted := hObserve.restrict_preimage
    (MeasurableSet.univ.prod ExponentialOrigin.measurableSet_cycleRegion)
  rw [hSet] at hRestricted
  rw [PoissonOriginCalibration.samplingLaw, Measure.map_smul _ measurable_observe.aemeasurable,
    hRestricted.map_eq, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.prod_smul_right,
    ExponentialOrigin.gapAgeLaw_eq_cycle (rate := (rate : ℝ)) hr,
    ENNReal.ofReal_coe_nnreal]

def data (pair : BilateralRenewal.Gaps × ℝ) : Rest × (ℝ × ℝ) :=
  (IIDSplit.rest pair.1, (pair.2, BilateralRenewal.roof pair.1 - pair.2))

theorem measurable_data : Measurable data :=
  (IIDSplit.measurable_rest.comp measurable_fst).prodMk
    PoissonOriginCalibration.measurable_ageResidual

/-- All gaps away from the origin remain independent of the two exponential
half-gaps at the origin. This gives the complete independent-gap generator,
not just its two-dimensional age/residual marginal. -/
theorem data_distribution {rate : ℝ≥0} (hr : 0 < rate) :
    (PoissonOriginCalibration.samplingLaw rate).map data =
      (IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        ((expMeasure (rate : ℝ)).prod (expMeasure (rate : ℝ))) := by
  have := isProbabilityMeasure_expMeasure (show 0 < (rate : ℝ) from hr)
  have hGapAge : IsProbabilityMeasure (ExponentialOrigin.gapAgeLaw (rate : ℝ)) := by
    rw [← ExponentialOrigin.independent_exponentials_combine (rate := (rate : ℝ)) hr]
    infer_instance
  have hMap : Measurable (Prod.map (id : Rest → Rest) ExponentialOrigin.split) :=
    measurable_id.prodMap ExponentialOrigin.measurable_split
  have hFunction : data = (Prod.map (id : Rest → Rest) ExponentialOrigin.split) ∘ observe := by rfl
  rw [hFunction, ← Measure.map_map hMap measurable_observe, gapAge_rest_distribution hr,
    ← Measure.map_prod_map _ _ measurable_id ExponentialOrigin.measurable_split,
    Measure.map_id, ExponentialOrigin.gapAgeLaw_split (rate := (rate : ℝ)) hr]

noncomputable def rebuild (sample : Rest × (ℝ × ℝ)) : BilateralRenewal.Gaps × ℝ :=
  ((fun i : ℤ => if h : i = 0 then Real.toNNReal (sample.2.1 + sample.2.2)
      else sample.1 ⟨i, h⟩), sample.2.1)

theorem measurable_rebuild : Measurable rebuild := by
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    by_cases h : i = 0
    · subst i
      change Measurable (fun sample : Rest × (ℝ × ℝ) => Real.toNNReal (sample.2.1 + sample.2.2))
      fun_prop
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (⟨i, h⟩ : IIDSplit.NonzeroIndex)).comp measurable_fst
  · exact measurable_snd.fst

theorem rebuild_data (pair : BilateralRenewal.Gaps × ℝ) : rebuild (data pair) = pair := by
  apply Prod.ext
  · funext i
    by_cases h : i = 0
    · subst i
      simp [rebuild, data, BilateralRenewal.roof]
    · simp [rebuild, data, IIDSplit.rest, h]
  · rfl

/-- The stationary source is generated by independent exponential age,
residual, and all remaining gaps. The earlier cycle construction proves that
this explicit generator has a law invariant under every real-time shift. -/
theorem sourceLaw_independent_gap_generator {rate : ℝ≥0} (hr : 0 < rate) :
    EquilibriumExponential.sourceLaw rate =
      (((IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        ((expMeasure (rate : ℝ)).prod (expMeasure (rate : ℝ)))).map
          (BilateralRenewal.state ∘ rebuild)) := by
  have hRecover : ((PoissonOriginCalibration.samplingLaw rate).map data).map rebuild =
      PoissonOriginCalibration.samplingLaw rate := by
    rw [Measure.map_map measurable_rebuild measurable_data,
      show rebuild ∘ data = id from funext rebuild_data, Measure.map_id]
  have h := congrArg (fun measure : Measure (BilateralRenewal.Gaps × ℝ) =>
    measure.map BilateralRenewal.state) hRecover
  rw [Measure.map_map BilateralRenewal.measurable_state measurable_rebuild,
    data_distribution hr, PoissonOriginCalibration.samplingLaw_map_state hr] at h
  exact h.symm

end ButterflyQueues.ExponentialSourceFactorization
