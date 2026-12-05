module
public import ButterflyQueues.ExponentialIndependentIncrements

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.ExponentialVoidLaw
open BilateralRenewal ExponentialStationaryGenerator LCFSFutureInput

theorem futureTime_lower_bound (input : Future) (n : ℕ) :
    (input ⟨1, by omega⟩ : ℝ) ≤ futureTime input n :=
  Finset.single_le_sum (fun (k : ℕ) (_ : k ∈ Finset.range (n + 1)) =>
    NNReal.coe_nonneg (input ⟨(k : ℤ) + 1, by omega⟩)) (Finset.mem_range.mpr (Nat.succ_pos n))

theorem futureProcess_void (input : Future) (hResidual : 0 < input ⟨1, by omega⟩) (T : ℝ) :
    futureProcess input (Set.Ioo 0 T) = 0 ↔ T ≤ (input ⟨1, by omega⟩ : ℝ) := by
  rw [futureProcess, Measure.sum_apply _ measurableSet_Ioo, tsum_eq_zero_iff]
  constructor
  · intro h
    have hZero := (dirac_eq_zero_iff_notMem measurableSet_Ioo).mp (h 0)
    have hTime0 : futureTime input 0 = (input ⟨1, by omega⟩ : ℝ) := by simp [futureTime]
    rw [hTime0] at hZero
    change ¬ (0 < (input ⟨1, by omega⟩ : ℝ) ∧ (input ⟨1, by omega⟩ : ℝ) < T) at hZero
    have hPos : (0 : ℝ) < input ⟨1, by omega⟩ := hResidual
    exact le_of_not_gt (fun hlt => hZero ⟨hPos, hlt⟩)
  · intro h n
    apply (dirac_eq_zero_iff_notMem measurableSet_Ioo).mpr
    intro hInside
    have hLower := futureTime_lower_bound input n
    exact not_lt_of_ge (h.trans hLower) hInside.2

theorem sample_void (array : Gaps) (hResidual : 0 < array 1) (T : ℝ) :
    BilateralRenewal.state (sample array) (Set.Ioo 0 T) = 0 ↔ T ≤ (array 1 : ℝ) := by
  have hCount := congrArg (fun events : Measure ℝ => events (Set.Ioo 0 T)) (future_sample_eq array hResidual)
  have hSubset : Set.Ioo 0 T ⊆ Set.Ioi (0 : ℝ) := fun _ hx => hx.1
  rw [PoissonDeparture.future, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hSubset] at hCount
  rw [hCount]
  exact futureProcess_void _ hResidual T

theorem source_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving (BilateralRenewal.state ∘ sample)
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.sourceLaw rate) :=
  (show MeasurePreserving BilateralRenewal.state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) from
    ⟨BilateralRenewal.measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩).comp
      (sample_preserving hr)

/-- Exact void probability for the actual stationary source, proved from
its independent residual clock rather than assumed as a Poisson property. -/
theorem source_interval_void {rate : ℝ≥0} (hr : 0 < rate) (T : ℝ) (hT : 0 ≤ T) :
    (EquilibriumExponential.sourceLaw rate) {events | events (Set.Ioo 0 T) = 0} =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * T)) := by
  have hVoid : MeasurableSet {events : Measure ℝ | events (Set.Ioo 0 T) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioo) measurable_const
  have hs := source_preserving hr
  rw [← hs.map_eq, Measure.map_apply hs.measurable hVoid]
  have hSets : (BilateralRenewal.state ∘ sample) ⁻¹'
      {events : Measure ℝ | events (Set.Ioo 0 T) = 0} =ᵐ[EquilibriumExponential.gapProcessLaw rate]
      (fun array : Gaps => (array 1 : ℝ)) ⁻¹' Set.Ici T := by
    filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
    exact sample_void array (by exact_mod_cast hp 1) T
  rw [measure_congr hSets]
  have := EquilibriumExponential.gapMeasure_probability hr
  have hCoordinate : MeasurePreserving (fun array : Gaps => (array 1 : ℝ))
      (EquilibriumExponential.gapProcessLaw rate) (expMeasure (rate : ℝ)) :=
    (show MeasurePreserving ((↑) : ℝ≥0 → ℝ) (EquilibriumExponential.gapMeasure rate)
        (expMeasure (rate : ℝ)) from
      ⟨measurable_coe_nnreal_real, EquilibriumExponential.gapMeasure_map_coe hr⟩).comp
        (measurePreserving_eval_infinitePi (fun _ : ℤ => EquilibriumExponential.gapMeasure rate) 1)
  rw [← Measure.map_apply hCoordinate.measurable measurableSet_Ici, hCoordinate.map_eq]
  exact PoissonRemainingKernel.exponential_survival (show (0 : ℝ) < rate from hr) T hT

theorem interval_count_translate (events : Measure ℝ) (a T : ℝ) :
    (BilateralRenewal.moveOrigin a events) (Set.Ioo 0 T) = events (Set.Ioo a (a + T)) := by
  have hShift : Measurable (fun x : ℝ => x - a) := measurable_id.sub_const a
  rw [BilateralRenewal.moveOrigin, Measure.map_apply hShift measurableSet_Ioo]
  congr 1
  ext x
  change (0 < x - a ∧ x - a < T) ↔ (a < x ∧ x < a + T)
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem source_interval_void_shifted {rate : ℝ≥0} (hr : 0 < rate) (a T : ℝ) (hT : 0 ≤ T) :
    (EquilibriumExponential.sourceLaw rate) {events | events (Set.Ioo a (a + T)) = 0} =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * T)) := by
  have hVoid : MeasurableSet {events : Measure ℝ | events (Set.Ioo 0 T) = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioo) measurable_const
  have h := (EquilibriumExponential.moveOrigin_preserving rate a).measure_preimage hVoid.nullMeasurableSet
  have hPreimage : BilateralRenewal.moveOrigin a ⁻¹'
      {events : Measure ℝ | events (Set.Ioo 0 T) = 0} =
      {events : Measure ℝ | events (Set.Ioo a (a + T)) = 0} := by
    ext events
    change ((moveOrigin a events) (Set.Ioo 0 T) = 0) ↔ (events (Set.Ioo a (a + T)) = 0)
    rw [interval_count_translate]
  rw [hPreimage] at h
  exact h.trans (source_interval_void hr T hT)

/-- Exact empty-bin probabilities on half-open intervals, with endpoint
handling justified by the proved absence of deterministic source atoms. -/
theorem source_Ioc_void {rate : ℝ≥0} (hr : 0 < rate) (a T : ℝ) (hT : 0 ≤ T) :
    (EquilibriumExponential.sourceLaw rate) {events | events (Set.Ioc a (a + T)) = 0} =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * T)) := by
  have hSets : {events : Measure ℝ | events (Set.Ioc a (a + T)) = 0} =ᵐ[EquilibriumExponential.sourceLaw rate]
      {events : Measure ℝ | events (Set.Ioo a (a + T)) = 0} := by
    filter_upwards [ExponentialIndependentIncrements.source_no_atom hr (a + T)] with events hp
    have h := measure_congr (Ioo_ae_eq_Ioc' (a := a) hp)
    change (events (Set.Ioc a (a + T)) = 0) ↔ (events (Set.Ioo a (a + T)) = 0)
    rw [h]
  rw [measure_congr hSets]
  exact source_interval_void_shifted hr a T hT
end ButterflyQueues.ExponentialVoidLaw
