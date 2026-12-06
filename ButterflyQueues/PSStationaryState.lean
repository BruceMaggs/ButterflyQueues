module
public import ButterflyQueues.PSPastReset
public import ButterflyQueues.EquilibriumExponential
public import ButterflyQueues.PoissonOriginCalibration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Order.Int.LeastGreatest

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PSStationaryState
open PSServiceDynamics PSArrivalDynamics PSPastReset BilateralRenewal

def Bracket (gaps : Gaps) (t : ℝ) (i : ℤ) : Prop :=
  anchor gaps i ≤ t ∧ t < anchor gaps (i + 1)

theorem bracket_unique {gaps : Gaps} {t : ℝ} {i j : ℤ}
    (hi : Bracket gaps t i) (hj : Bracket gaps t j) : i = j := by
  by_contra hNe
  rcases lt_or_gt_of_ne hNe with h | h
  · have := anchor_monotone gaps (show i + 1 ≤ j by omega)
    exact not_lt_of_ge (this.trans hj.1) hi.2
  · have := anchor_monotone gaps (show j + 1 ≤ i by omega)
    exact not_lt_of_ge (this.trans hi.1) hj.2

def chosen (gaps : Gaps) (t : ℝ) : ℤ :=
  Equiv.intEquivNat.symm (Nat.nth (fun n => Bracket gaps t (Equiv.intEquivNat.symm n)) 0)

theorem chosen_eq {gaps : Gaps} {t : ℝ} {i : ℤ} (hi : Bracket gaps t i) : chosen gaps t = i := by
  classical
  have hExists : ∃ n : ℕ, Bracket gaps t (Equiv.intEquivNat.symm n) :=
    ⟨Equiv.intEquivNat i, by simpa using hi⟩
  apply bracket_unique _ hi
  unfold chosen
  rw [Nat.nth_zero_of_exists hExists]
  exact Nat.find_spec hExists

theorem measurableSet_bracket (i : ℤ) :
    MeasurableSet {pair : Gaps × ℝ | Bracket pair.1 pair.2 i} :=
  (measurableSet_le ((measurable_anchor i).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_anchor (i + 1)).comp measurable_fst))

theorem measurableSet_hasBracket :
    MeasurableSet {pair : Gaps × ℝ | ∃ i : ℤ, Bracket pair.1 pair.2 i} := by
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion measurableSet_bracket

theorem measurable_chosen : Measurable (fun pair : Gaps × ℝ => chosen pair.1 pair.2) :=
  (measurable_of_countable Equiv.intEquivNat.symm).comp
    (BilateralSelection.measurable_nth _ (fun _n => measurableSet_bracket _) 0)

/-- The finite PS residual state at an arbitrary real observation time. The
fallback handles irregular clocks with no arrival interval containing t. -/
def current (gaps : Gaps) (t : ℝ) : State := by
  classical
  exact if ∃ i : ℤ, Bracket gaps t i then
    serve (Real.toNNReal (t - anchor gaps (chosen gaps t)))
      (stack (anchor gaps) (chosen gaps t))
  else []

theorem current_eq {gaps : Gaps} {t : ℝ} {i : ℤ} (hi : Bracket gaps t i) :
    current gaps t = serve (Real.toNNReal (t - anchor gaps i)) (stack (anchor gaps) i) := by
  rw [current, ite_eq_left ⟨i, hi⟩, chosen_eq hi]

theorem measurable_current : Measurable (fun pair : Gaps × ℝ => current pair.1 pair.2) := by
  have hAnchor : Measurable (fun pair : ℤ × Gaps => anchor pair.2 pair.1) :=
    measurable_from_prod_countable_right measurable_anchor
  have hStack : Measurable (fun pair : ℤ × Gaps => stack (anchor pair.2) pair.1) := by
    apply measurable_from_prod_countable_right
    intro i
    exact (measurable_stack i).comp (measurable_pi_iff.mpr measurable_anchor)
  have hIndex : Measurable (fun pair : Gaps × ℝ => (chosen pair.1 pair.2, pair.1)) :=
    measurable_chosen.prodMk measurable_fst
  exact Measurable.ite measurableSet_hasBracket
    (measurable_serve.comp
      ((measurable_real_toNNReal.comp (measurable_snd.sub (hAnchor.comp hIndex))).prodMk (hStack.comp hIndex)))
    measurable_const

theorem anchor_advance (gaps : Gaps) (i : ℤ) :
    anchor (advance gaps) i = anchor gaps (i + 1) - roof gaps := by
  change anchor (fun j => gaps (j + 1)) i = _
  rw [anchor_relabel]
  have hOne : anchor gaps 1 = roof gaps := by
    simpa only [zero_add, anchor_zero, roof] using anchor_succ gaps 0
  rw [hOne]

theorem bracket_advance (gaps : Gaps) (t : ℝ) (i : ℤ) :
    Bracket (advance gaps) t i ↔ Bracket gaps (t + roof gaps) (i + 1) := by
  simp only [Bracket, anchor_advance]
  constructor <;> rintro ⟨hOne, hTwo⟩ <;> constructor <;> linarith

theorem stack_advance (gaps : Gaps) (i : ℤ) :
    stack (anchor (advance gaps)) i = stack (anchor gaps) (i + 1) := by
  have hAnchor : anchor (advance gaps) = fun j => anchor gaps (j + 1) + -(roof gaps) := by
    funext j
    simpa only [sub_eq_add_neg] using anchor_advance gaps j
  rw [hAnchor, stack_translate, stack_relabel]

theorem current_advance (gaps : Gaps) (t : ℝ) :
    current (advance gaps) t = current gaps (t + roof gaps) := by
  by_cases h : ∃ i : ℤ, Bracket (advance gaps) t i
  · obtain ⟨i, hi⟩ := h
    rw [current_eq hi, current_eq ((bracket_advance gaps t i).mp hi), stack_advance]
    rw [anchor_advance]
    congr 2
    ring
  · have hOld : ¬∃ i : ℤ, Bracket gaps (t + roof gaps) i := by
      rintro ⟨i, hi⟩
      apply h
      refine ⟨i - 1, (bracket_advance gaps t (i - 1)).mpr ?_⟩
      simpa only [sub_add_cancel] using hi
    simp only [current, h, hOld, ↓reduceIte]

abbrev Observation := Measure ℝ × (ℝ → State)

def observe (pair : Gaps × ℝ) : Observation :=
  (BilateralRenewal.state pair, fun t => current pair.1 (pair.2 + t))

theorem measurable_observe : Measurable observe := by
  apply BilateralRenewal.measurable_state.prodMk
  apply measurable_pi_iff.mpr
  intro t
  exact measurable_current.comp (measurable_fst.prodMk (measurable_snd.add_const t))

def move (h : ℝ) (observation : Observation) : Observation :=
  (moveOrigin h observation.1, fun t => observation.2 (t + h))

theorem measurable_move (h : ℝ) : Measurable (move h) :=
  ((measurable_moveOrigin h).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr (fun t => (measurable_pi_apply (t + h)).comp measurable_snd))

theorem move_inverse (h : ℝ) (observation : Observation) : move h (move (-h) observation) = observation := by
  apply Prod.ext
  · exact moveOrigin_inverse h _
  · funext t
    change observation.2 (t + h + -h) = observation.2 t
    exact congrArg observation.2 (by ring)

theorem observe_phase (gaps : Gaps) (t h : ℝ) : observe (gaps, t + h) = move h (observe (gaps, t)) := by
  apply Prod.ext
  · exact BilateralRenewal.state_phase gaps t h
  · funext s
    change current gaps (t + h + s) = current gaps (t + (s + h))
    congr 1
    ring

theorem observe_cycle (gaps : Gaps) (t : ℝ) :
    observe (gaps, t + roof gaps) = observe (advance gaps, t) := by
  apply Prod.ext
  · exact BilateralRenewal.state_cycle gaps t
  · funext s
    change current gaps (t + roof gaps + s) = current (advance gaps) (t + s)
    rw [current_advance]
    congr 1
    ring

def law (rate : ℝ≥0) : Measure Observation :=
  CycleStationarity.law (EquilibriumExponential.gapProcessLaw rate) observe roof rate

theorem law_probability {rate : ℝ≥0} (hr : 0 < rate) : IsProbabilityMeasure (law rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  exact CycleStationarity.law_probability _ observe measurable_observe roof measurable_roof rate
    (by rw [EquilibriumExponential.roof_lintegral hr, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
      mul_inv_cancel₀ (show (rate : ℝ) ≠ 0 from ne_of_gt hr), ENNReal.ofReal_one])

theorem law_stationary {rate : ℝ≥0} (hr : 0 < rate) (h : ℝ) :
    MeasurePreserving (move h) (law rate) (law rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  exact ⟨measurable_move h, CycleStationarity.law_stationary _ roof measurable_roof roof_nonneg
    advance (EquilibriumExponential.advance_preserving hr) observe measurable_observe
    move measurable_move move_inverse observe_phase observe_cycle rate h⟩

theorem joint_state_source_stationary {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    IdentDistrib
      (fun observation : Observation => (observation.2 t, moveOrigin t observation.1))
      (fun observation : Observation => (observation.2 0, observation.1))
      (law rate) (law rate) := by
  have hMove : IdentDistrib (move t) id (law rate) (law rate) :=
    ⟨(measurable_move t).aemeasurable, measurable_id.aemeasurable,
      by rw [Measure.map_id]; exact (law_stationary hr t).map_eq⟩
  have hEval : Measurable (fun observation : Observation => (observation.2 0, observation.1)) :=
    ((measurable_pi_apply 0).comp measurable_snd).prodMk measurable_fst
  have hIdent := hMove.comp hEval
  change IdentDistrib
    (fun observation : Observation => (observation.2 (0 + t), moveOrigin t observation.1))
    (fun observation : Observation => (observation.2 0, observation.1)) (law rate) (law rate) at hIdent
  simpa only [zero_add] using hIdent

/-- The source marginal is the original external source by exact measure
equality. No independent construction of arrivals is silently substituted. -/
theorem law_arrival_marginal {rate : ℝ≥0} (hr : 0 < rate) :
    (law rate).map Prod.fst = EquilibriumExponential.sourceLaw rate := by
  unfold law CycleStationarity.law CycleStationarity.window
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst measurable_observe]
  rw [EquilibriumExponential.sourceLaw, ite_eq_right (ne_of_gt hr)]
  rfl

theorem ae_anchor_stable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate,
      TwoSidedFifo.BackwardStable (anchor gaps) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have hInt : Integrable (fun gap : ℝ≥0 => 1 - (gap : ℝ)) (EquilibriumExponential.gapMeasure rate) :=
    (integrable_const (1 : ℝ)).sub (EquilibriumExponential.gapMeasure_integrable hr)
  have hMean : (∫ gap : ℝ≥0, 1 - (gap : ℝ) ∂EquilibriumExponential.gapMeasure rate) < 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) (EquilibriumExponential.gapMeasure_integrable hr),
      integral_const, probReal_univ, one_smul, EquilibriumExponential.gapMeasure_mean hr]
    have hInv : 1 < (rate : ℝ)⁻¹ := (one_lt_inv₀ (show (0 : ℝ) < rate from hr)).mpr hRate
    linarith
  have hDrift := QueueInput.observable_backward_drift (EquilibriumExponential.gapMeasure rate)
    (fun gap : ℝ≥0 => 1 - (gap : ℝ))
    (measurable_const.sub measurable_coe_nnreal_real) hInt hMean
  filter_upwards [hDrift] with gaps hGaps
  have hIncrement : TwoSidedFifo.increment (anchor gaps) = fun i => 1 - (gaps i : ℝ) := by
    funext i
    simp only [TwoSidedFifo.increment, anchor_succ]
    ring
  intro i
  rw [hIncrement]
  exact hGaps i

theorem current_workload {gaps : Gaps} (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    {t : ℝ} {i : ℤ} (hi : Bracket gaps t i) :
    ((current gaps t).sum : ℝ) =
      max 0 (TwoSidedFifo.waiting (anchor gaps) i + 1 - (t - anchor gaps i)) := by
  rw [current_eq hi, sum_serve _ _ (stack_ordered (anchor gaps) i), NNReal.coe_sub_def,
    stack_workload _ (anchor_monotone gaps) hStable,
    Real.coe_toNNReal _ (sub_nonneg.mpr hi.1), max_comm]

theorem current_unit_bound (gaps : Gaps) (t : ℝ) : ∀ r ∈ current gaps t, r ≤ 1 := by
  unfold current
  split_ifs
  · exact serve_bound _ 1 _ (stack_unit_bound _ _)
  · simp

/-- The real-time trajectory follows the same work-conserving PS flow
between arrivals as the finite-history stack. -/
theorem current_between_arrivals {gaps : Gaps} {s t : ℝ} {i : ℤ}
    (hs : Bracket gaps s i) (ht : Bracket gaps t i) (hst : s ≤ t) :
    current gaps t = serve (Real.toNNReal (t - s)) (current gaps s) := by
  rw [current_eq hs, current_eq ht, serve_add _ (stack_ordered (anchor gaps) i)]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hs.1),
    Real.coe_toNNReal _ (sub_nonneg.mpr ht.1), Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  ring

theorem current_at_arrival {gaps : Gaps} (hPositive : ∀ j, 0 < gaps j) (i : ℤ) :
    current gaps (anchor gaps i) = stack (anchor gaps) i := by
  have hi : Bracket gaps (anchor gaps i) i := by
    refine ⟨le_rfl, ?_⟩
    rw [anchor_succ]
    exact lt_add_of_pos_right _ (hPositive i)
  rw [current_eq hi, sub_self, Real.toNNReal_zero]
  exact serve_zero_of_positive (stack_positive _ _)

theorem exists_bracket (gaps : Gaps)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop) (t : ℝ) :
    ∃ i : ℤ, Bracket gaps t i := by
  let stream := TwoSidedMerge.ofStableArrivals (anchor gaps) (anchor_monotone gaps) hStable hFuture
  obtain ⟨past, hPast⟩ := stream.past t
  obtain ⟨future, hFuture⟩ := stream.future t
  have hBound : ∃ b : ℤ, ∀ z : ℤ, anchor gaps z ≤ t → z ≤ b := by
    refine ⟨future, ?_⟩
    intro z hz
    by_contra hNot
    have hOrdered := anchor_monotone gaps (show future ≤ z by omega)
    change anchor gaps future > t at hFuture
    linarith
  obtain ⟨i, hi, hMax⟩ := Int.exists_greatest_of_bdd hBound
    ⟨past, le_of_lt hPast⟩
  refine ⟨i, hi, ?_⟩
  by_contra hNot
  have := hMax (i + 1) (le_of_not_gt hNot)
  omega

/-- The same original equilibrium gap/phase sampling law now carries both
the external point measure and the stationary residual-stack trajectory. -/
theorem samplingLaw_map_observe (rate : ℝ≥0) :
    (PoissonOriginCalibration.samplingLaw rate).map observe = law rate := by
  rw [PoissonOriginCalibration.samplingLaw, Measure.map_smul _ measurable_observe.aemeasurable]
  rfl

theorem ae_sampling_stable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      TwoSidedFifo.BackwardStable (anchor pair.1) := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae (ae_anchor_stable hr hRate)
  exact Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) _

/-- Almost surely every observation time has a finite causal replay from
an empty point in the past; the irregular-clock fallback is never used. -/
theorem ae_finite_past_representation {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ t : ℝ, ∃ i : ℤ,
      Bracket pair.1 (pair.2 + t) i ∧
      (observe pair).2 t = serve (Real.toNNReal (pair.2 + t - anchor pair.1 i))
        (run [1] (gapsFrom (anchor pair.1) (i - (distance (anchor pair.1) i : ℤ)))
          (distance (anchor pair.1) i)) := by
  have hRegular := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.clock_ae_regular hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hRegular
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  filter_upwards [ae_sampling_stable hr hRate, hScaled] with pair hStable hClock
  intro t
  obtain ⟨i, hi⟩ := exists_bracket pair.1 hStable hClock.2.1 (pair.2 + t)
  exact ⟨i, hi, current_eq hi⟩

end ButterflyQueues.PSStationaryState
