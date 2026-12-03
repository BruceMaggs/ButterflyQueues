module
public import ButterflyQueues.BilateralRenewal
public import ButterflyQueues.ExponentialMoments
public import ButterflyQueues.IIDInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.EquilibriumExponential

noncomputable def gapMeasure (rate : ℝ≥0) : Measure ℝ≥0 :=
  (expMeasure (rate : ℝ)).map Real.toNNReal

theorem gapMeasure_probability {rate : ℝ≥0} (hr : 0 < rate) :
    IsProbabilityMeasure (gapMeasure rate) := by
  have := isProbabilityMeasure_expMeasure (show 0 < (rate : ℝ) from hr)
  unfold gapMeasure
  infer_instance

theorem gapMeasure_map_coe {rate : ℝ≥0} (hr : 0 < rate) :
    (gapMeasure rate).map ((↑) : ℝ≥0 → ℝ) = expMeasure (rate : ℝ) := by
  unfold gapMeasure
  rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hEqual : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[expMeasure (rate : ℝ)] id := by
    filter_upwards [QueueInput.expMeasure_ae_pos (show 0 < (rate : ℝ) from hr)] with x hx
    exact Real.coe_toNNReal _ hx.le
  rw [Measure.map_congr hEqual, Measure.map_id]

theorem gapMeasure_coe_law {rate : ℝ≥0} (hr : 0 < rate) :
    IdentDistrib ((↑) : ℝ≥0 → ℝ) id (gapMeasure rate) (expMeasure (rate : ℝ)) :=
  ⟨measurable_coe_nnreal_real.aemeasurable, measurable_id.aemeasurable,
    by rw [gapMeasure_map_coe hr, Measure.map_id]⟩

theorem gapMeasure_integrable {rate : ℝ≥0} (hr : 0 < rate) :
    Integrable ((↑) : ℝ≥0 → ℝ) (gapMeasure rate) :=
  (gapMeasure_coe_law hr).integrable_iff.mpr (QueueInput.integrable_expMeasure_id hr)

theorem gapMeasure_mean {rate : ℝ≥0} (hr : 0 < rate) :
    ∫ gap : ℝ≥0, (gap : ℝ) ∂gapMeasure rate = (rate : ℝ)⁻¹ := by
  rw [(gapMeasure_coe_law hr).integral_eq]
  exact QueueInput.integral_expMeasure_id hr

noncomputable def gapProcessLaw (rate : ℝ≥0) : Measure BilateralRenewal.Gaps :=
  QueueInput.inputLaw (gapMeasure rate)

theorem gapProcess_probability {rate : ℝ≥0} (hr : 0 < rate) :
    IsProbabilityMeasure (gapProcessLaw rate) := by
  have := gapMeasure_probability hr
  unfold gapProcessLaw
  infer_instance

theorem advance_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving BilateralRenewal.advance (gapProcessLaw rate) (gapProcessLaw rate) := by
  have := gapMeasure_probability hr
  refine ⟨BilateralRenewal.measurable_advance, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => gapMeasure rate) (f := fun i : ℤ => i + 1)
    (fun _ _ h => add_right_cancel h)

theorem roof_integrable {rate : ℝ≥0} (hr : 0 < rate) :
    Integrable BilateralRenewal.roof (gapProcessLaw rate) := by
  have := gapMeasure_probability hr
  exact (QueueInput.coordinate_preserving (gapMeasure rate) 0).integrable_comp_of_integrable
    (gapMeasure_integrable hr)

theorem roof_mean {rate : ℝ≥0} (hr : 0 < rate) :
    ∫ gaps, BilateralRenewal.roof gaps ∂gapProcessLaw rate = (rate : ℝ)⁻¹ := by
  have := gapMeasure_probability hr
  have h := (QueueInput.observable_law (gapMeasure rate) ((↑) : ℝ≥0 → ℝ)
    measurable_coe_nnreal_real 0).integral_eq
  exact h.trans (gapMeasure_mean hr)

theorem roof_lintegral {rate : ℝ≥0} (hr : 0 < rate) :
    ∫⁻ gaps, ENNReal.ofReal (BilateralRenewal.roof gaps) ∂gapProcessLaw rate =
      ENNReal.ofReal ((rate : ℝ)⁻¹) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (roof_integrable hr)
    (Eventually.of_forall BilateralRenewal.roof_nonneg), roof_mean hr]

/-- The time-stationary equilibrium law on real-line point measures. A cycle
is length-biased by occupation measure, with normalization equal to the rate.
At rate zero the configuration is empty with probability one. -/
noncomputable def sourceLaw (rate : ℝ≥0) : Measure (Measure ℝ) :=
  if rate = 0 then Measure.dirac 0 else
    CycleStationarity.law (gapProcessLaw rate) BilateralRenewal.state BilateralRenewal.roof rate

theorem sourceLaw_probability (rate : ℝ≥0) : IsProbabilityMeasure (sourceLaw rate) := by
  by_cases hZero : rate = 0
  · simp only [sourceLaw, ite_eq_left hZero]
    infer_instance
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hZero
    have := gapProcess_probability hr
    rw [sourceLaw, ite_eq_right hZero]
    apply CycleStationarity.law_probability (gapProcessLaw rate) BilateralRenewal.state
      BilateralRenewal.measurable_state BilateralRenewal.roof BilateralRenewal.measurable_roof rate
    rw [roof_lintegral hr, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
      mul_inv_cancel₀ (show (rate : ℝ) ≠ 0 from ne_of_gt hr), ENNReal.ofReal_one]

theorem sourceLaw_stationary (rate : ℝ≥0) (h : ℝ) :
    (sourceLaw rate).map (BilateralRenewal.moveOrigin h) = sourceLaw rate := by
  by_cases hZero : rate = 0
  · simp only [sourceLaw, ite_eq_left hZero]
    rw [Measure.map_dirac' (BilateralRenewal.measurable_moveOrigin h)]
    simp [BilateralRenewal.moveOrigin]
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hZero
    have := gapProcess_probability hr
    simp only [sourceLaw, ite_eq_right hZero]
    exact CycleStationarity.law_stationary (gapProcessLaw rate)
      BilateralRenewal.roof BilateralRenewal.measurable_roof BilateralRenewal.roof_nonneg
      BilateralRenewal.advance (advance_preserving hr)
      BilateralRenewal.state BilateralRenewal.measurable_state
      BilateralRenewal.moveOrigin BilateralRenewal.measurable_moveOrigin
      BilateralRenewal.moveOrigin_inverse BilateralRenewal.state_phase BilateralRenewal.state_cycle
      rate h

theorem moveOrigin_preserving (rate : ℝ≥0) (h : ℝ) :
    MeasurePreserving (BilateralRenewal.moveOrigin h) (sourceLaw rate) (sourceLaw rate) :=
  ⟨BilateralRenewal.measurable_moveOrigin h, sourceLaw_stationary rate h⟩

theorem gaps_ae_positive {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ gaps ∂gapProcessLaw rate, ∀ i : ℤ, 0 < (gaps i : ℝ) := by
  have := gapMeasure_probability hr
  have hOne : ∀ᵐ (gap : ℝ≥0) ∂gapMeasure rate, 0 < (gap : ℝ) :=
    (gapMeasure_coe_law hr).symm.ae_snd (p := fun x : ℝ => 0 < x) measurableSet_Ioi
      (QueueInput.expMeasure_ae_pos (show 0 < (rate : ℝ) from hr))
  rw [ae_all_iff]
  intro i
  exact (QueueInput.coordinate_preserving (gapMeasure rate) i).quasiMeasurePreserving.ae hOne

theorem anchor_future_average {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ gaps ∂gapProcessLaw rate, Tendsto
      (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ) / (n : ℝ))
      atTop (𝓝 (rate : ℝ)⁻¹) := by
  have := gapMeasure_probability hr
  have h := QueueInput.observable_average (gapMeasure rate) ((↑) : ℝ≥0 → ℝ)
    measurable_coe_nnreal_real (gapMeasure_integrable hr)
    (fun n : ℕ => (n : ℤ)) (by exact_mod_cast Int.ofNat_injective)
  rw [gapMeasure_mean hr] at h
  filter_upwards [h] with gaps hGaps
  simpa only [BilateralRenewal.anchor_nat, Loynes.forwardSum] using hGaps

theorem anchor_past_average {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ gaps ∂gapProcessLaw rate, Tendsto
      (fun n : ℕ => BilateralRenewal.anchor gaps (-(n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-(rate : ℝ)⁻¹)) := by
  have := gapMeasure_probability hr
  have h := QueueInput.observable_average (gapMeasure rate) ((↑) : ℝ≥0 → ℝ)
    measurable_coe_nnreal_real (gapMeasure_integrable hr)
    (fun n : ℕ => -1 - (n : ℤ)) (by
      intro a b hab
      change -1 - (a : ℤ) = -1 - (b : ℤ) at hab
      omega)
  rw [gapMeasure_mean hr] at h
  filter_upwards [h] with gaps hGaps
  simpa only [BilateralRenewal.anchor_neg_nat, neg_div, Loynes.forwardSum] using hGaps.neg

theorem clock_ae_regular {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ gaps ∂gapProcessLaw rate,
      StrictMono (BilateralRenewal.anchor gaps) ∧
      Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ)) atTop atTop ∧
      Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (-(n : ℤ))) atTop atBot := by
  filter_upwards [gaps_ae_positive hr, anchor_future_average hr, anchor_past_average hr]
    with gaps hPositive hFuture hPast
  refine ⟨?_, ?_, ?_⟩
  · apply strictMono_int_of_lt_succ
    intro i
    rw [BilateralRenewal.anchor_succ]
    exact lt_add_of_pos_right _ (hPositive i)
  · have hProduct := hFuture.pos_mul_atTop (inv_pos.mpr (show 0 < (rate : ℝ) from hr))
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    apply hProduct.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  · exact Loynes.drift_of_negative_average _ _
      (neg_neg_of_pos (inv_pos.mpr (show 0 < (rate : ℝ) from hr))) hPast

/-- A measurable property holding for every phase of almost every iid gap
sample also holds for the equilibrium point-process law. -/
theorem ae_source_of_gap_property {rate : ℝ≥0} (hr : 0 < rate)
    (property : Measure ℝ → Prop) (hMeasurable : MeasurableSet {points | property points})
    (hProperty : ∀ᵐ gaps ∂gapProcessLaw rate, ∀ phase : ℝ,
      property (BilateralRenewal.state (gaps, phase))) :
    ∀ᵐ points ∂sourceLaw rate, property points := by
  have := gapProcess_probability hr
  have hProduct : ∀ᵐ pair ∂(gapProcessLaw rate).prod (volume : Measure ℝ),
      property (BilateralRenewal.state pair) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae hProperty] with pair hPair
    exact hPair pair.2
  have hRestricted := ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) BilateralRenewal.roof)
  have hScaled := Measure.ae_smul_measure hRestricted (rate : ℝ≥0∞)
  rw [sourceLaw, ite_eq_right (ne_of_gt hr), CycleStationarity.law,
    CycleStationarity.window,
    ← Measure.map_smul _ BilateralRenewal.measurable_state.aemeasurable]
  exact (ae_map_iff BilateralRenewal.measurable_state.aemeasurable hMeasurable).mpr hScaled

def LocallyFinite (points : Measure ℝ) : Prop :=
  ∀ n : ℕ, points (Set.Icc (-(n : ℝ)) (n : ℝ)) ≠ ⊤

theorem measurableSet_locallyFinite : MeasurableSet {points : Measure ℝ | LocallyFinite points} :=
    by
  have hSet : {points : Measure ℝ | LocallyFinite points} = ⋂ n : ℕ,
      {points : Measure ℝ | points (Set.Icc (-(n : ℝ)) (n : ℝ)) ≠ ⊤} := by
    ext points
    simp [LocallyFinite]
  rw [hSet]
  apply MeasurableSet.iInter
  intro n
  exact ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
    (Measure.measurable_coe (measurableSet_Icc (a := -(n : ℝ)) (b := (n : ℝ))))).compl

theorem sourceLaw_ae_locallyFinite {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ points ∂sourceLaw rate, LocallyFinite points := by
  apply ae_source_of_gap_property hr LocallyFinite measurableSet_locallyFinite
  filter_upwards [clock_ae_regular hr] with gaps hRegular
  intro phase n
  exact BilateralRenewal.state_Icc_ne_top gaps hRegular.2.1 hRegular.2.2 phase _ _

end ButterflyQueues.EquilibriumExponential
