module
public import ButterflyQueues.ExponentialSourceFactorization
public import ButterflyQueues.PoissonInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Function Filter
open scoped NNReal ENNReal

namespace ButterflyQueues.StationaryFirstLevel

abbrev Innovation := ℝ≥0 × Bool
abbrev Sample := ℤ → Innovation
abbrev Snapshot := Bool → Measure MarkedCampbell.Mark

noncomputable def innovationLaw (rate : ℝ≥0) (p : unitInterval) : Measure Innovation :=
  (EquilibriumExponential.gapMeasure rate).prod (bernoulliMeasure true false p)

noncomputable def baseLaw (rate : ℝ≥0) (p : unitInterval) : Measure Sample :=
  QueueInput.inputLaw (innovationLaw rate p)

theorem innovation_probability {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (innovationLaw rate p) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  unfold innovationLaw
  infer_instance

theorem base_probability {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (baseLaw rate p) := by
  have := innovation_probability hr p
  unfold baseLaw
  infer_instance

def gaps (sample : Sample) : BilateralRenewal.Gaps := fun i => (sample i).1
def advance (sample : Sample) : Sample := fun i => sample (i + 1)
def roof (sample : Sample) : ℝ := ((sample 0).1 : ℝ)

theorem measurable_gaps : Measurable gaps :=
  measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).fst)

theorem measurable_roof : Measurable roof :=
  measurable_coe_nnreal_real.comp (measurable_pi_apply 0).fst

def increment (port : Bool) (sample : Sample) (i : ℤ) : ℝ :=
  QueueInput.routedWork port (sample i).2 - ((sample i).1 : ℝ)

noncomputable def waiting (port : Bool) (sample : Sample) (i : ℤ) : ℝ :=
  Loynes.backwardWorkload (increment port sample) i

noncomputable def duration (port : Bool) (sample : Sample) (i : ℤ) : ℝ≥0 :=
  Real.toNNReal (waiting port sample i + 1)

noncomputable def packets (port : Bool) (pair : Sample × ℝ) (i : ℤ) :
    Unit ⊕ MarkedCampbell.Mark :=
  if (pair.1 i).2 = port then
    Sum.inr (BilateralRenewal.anchor (gaps pair.1) i - pair.2, duration port pair.1 i)
  else Sum.inl ()

noncomputable def state (pair : Sample × ℝ) : Snapshot :=
  fun port => MarkedCampbell.countingMeasure (packets port pair)

theorem measurable_duration (port : Bool) (i : ℤ) :
    Measurable (fun sample => duration port sample i) := by
  apply Measurable.real_toNNReal
  apply Measurable.add _ measurable_const
  apply Loynes.measurable_backwardWorkload
  intro j
  exact ((measurable_of_countable (QueueInput.routedWork port)).comp
    (measurable_pi_apply j).snd).sub
      (measurable_coe_nnreal_real.comp (measurable_pi_apply j).fst)

theorem measurable_packets (port : Bool) (i : ℤ) :
    Measurable (fun pair => packets port pair i) := by
  apply Measurable.ite
    ((measurableSet_singleton port).preimage ((measurable_pi_apply i).comp measurable_fst).snd)
  · exact measurable_inr.comp
      ((((BilateralRenewal.measurable_anchor i).comp measurable_gaps).comp measurable_fst).sub
        measurable_snd |>.prodMk ((measurable_duration port i).comp measurable_fst))
  · exact measurable_const

theorem measurable_state : Measurable state :=
  measurable_pi_iff.mpr (fun port =>
    MarkedCampbell.measurable_countingMeasure (packets port) (measurable_packets port))

noncomputable def moveOrigin (h : ℝ) (snapshot : Snapshot) : Snapshot :=
  fun port => (snapshot port).map (MarkedCampbell.translate (-h))

theorem measurable_moveOrigin (h : ℝ) : Measurable (moveOrigin h) :=
  measurable_pi_iff.mpr (fun port =>
    (Measure.measurable_map _ (MarkedCampbell.measurable_translate (-h))).comp
      (measurable_pi_apply port))

theorem moveOrigin_inverse (h : ℝ) (snapshot : Snapshot) :
    moveOrigin h (moveOrigin (-h) snapshot) = snapshot := by
  funext port
  unfold moveOrigin
  rw [Measure.map_map (MarkedCampbell.measurable_translate (-h))
    (MarkedCampbell.measurable_translate (- -h))]
  have hFunction : MarkedCampbell.translate (-h) ∘ MarkedCampbell.translate (- -h) = id := by
    funext event
    simp [MarkedCampbell.translate]
  rw [hFunction, Measure.map_id]

theorem state_phase (sample : Sample) (t h : ℝ) :
    state (sample, t + h) = moveOrigin h (state (sample, t)) := by
  funext port
  have hPackets : packets port (sample, t + h) = fun i =>
      Sum.map id (MarkedCampbell.translate (-h)) (packets port (sample, t) i) := by
    funext i
    unfold packets
    split_ifs <;> simp only [Sum.map_inr, Sum.map_inl, id_eq, MarkedCampbell.translate]
    congr 2
    ring
  change MarkedCampbell.countingMeasure (packets port (sample, t + h)) = _
  rw [hPackets]
  exact MarkedCampbell.countingMeasure_translate_relabel (packets port (sample, t))
    (-h) (Equiv.refl ℤ)

theorem duration_advance (port : Bool) (sample : Sample) (i : ℤ) :
    duration port (advance sample) i = duration port sample (i + 1) := by
  unfold duration waiting
  have hIncrement : increment port (advance sample) = fun j => increment port sample (j + 1) := by
    rfl
  rw [hIncrement, Loynes.backwardWorkload_shift]

theorem state_cycle (sample : Sample) (t : ℝ) :
    state (sample, t + roof sample) = state (advance sample, t) := by
  have hArrival : ∀ i : ℤ, BilateralRenewal.anchor (gaps (advance sample)) i =
      BilateralRenewal.anchor (gaps sample) (i + 1) - roof sample := by
    intro i
    have h := BilateralRenewal.anchor_relabel (gaps sample) 1 i
    have hRoof : BilateralRenewal.anchor (gaps sample) 1 = roof sample := by
      rw [show (1 : ℤ) = 0 + 1 by omega, BilateralRenewal.anchor_succ,
        BilateralRenewal.anchor_zero]
      simp [gaps, roof]
    rw [hRoof] at h
    exact h
  funext port
  have hPackets : packets port (advance sample, t) =
      (packets port (sample, t + roof sample)) ∘ BilateralRenewal.nextLabel := by
    funext i
    simp only [packets, advance, Function.comp_apply, BilateralRenewal.nextLabel_apply]
    rw [hArrival, duration_advance]
    split_ifs
    · congr 2
      ring
    · rfl
  change MarkedCampbell.countingMeasure (packets port (sample, t + roof sample)) =
    MarkedCampbell.countingMeasure (packets port (advance sample, t))
  rw [hPackets]
  symm
  exact Measure.sum_comp_equiv BilateralRenewal.nextLabel
    (fun i => MarkedCampbell.eventMeasure (packets port (sample, t + roof sample) i))

theorem advance_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving advance (baseLaw rate p) (baseLaw rate p) := by
  have := innovation_probability hr p
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => innovationLaw rate p) (f := fun i : ℤ => i + 1)
    (fun _ _ h => add_right_cancel h)

/-- The equilibrium law of the two routed packet streams, marked by FIFO duration. -/
noncomputable def law (rate : ℝ≥0) (p : unitInterval) : Measure Snapshot :=
  CycleStationarity.law (baseLaw rate p) state roof rate

theorem law_stationary {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (h : ℝ) :
    (law rate p).map (moveOrigin h) = law rate p := by
  have := base_probability hr p
  exact CycleStationarity.law_stationary (baseLaw rate p) roof measurable_roof
    (fun sample => NNReal.coe_nonneg ((sample 0).1)) advance (advance_preserving hr p)
    state measurable_state moveOrigin measurable_moveOrigin moveOrigin_inverse
    state_phase state_cycle rate h

theorem roof_integrable {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    Integrable roof (baseLaw rate p) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := innovation_probability hr p
  exact (QueueInput.coordinate_preserving (innovationLaw rate p) 0).integrable_comp_of_integrable
      ((measurePreserving_fst (μ := EquilibriumExponential.gapMeasure rate)
        (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
          (EquilibriumExponential.gapMeasure_integrable hr))

theorem roof_mean {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    ∫ sample, roof sample ∂baseLaw rate p = (rate : ℝ)⁻¹ := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := innovation_probability hr p
  have hFirst := (QueueInput.observable_law (innovationLaw rate p)
    (fun x : Innovation => (x.1 : ℝ))
    (measurable_coe_nnreal_real.comp measurable_fst) 0).integral_eq
  have hMap := (measurePreserving_fst (μ := EquilibriumExponential.gapMeasure rate)
    (ν := bernoulliMeasure true false p)).map_eq
  have hSecond := (integral_map (μ := innovationLaw rate p) measurable_fst.aemeasurable
    (measurable_coe_nnreal_real.aestronglyMeasurable)).symm
  change (innovationLaw rate p).map Prod.fst = _ at hMap
  rw [hMap] at hSecond
  exact hFirst.trans (hSecond.trans (EquilibriumExponential.gapMeasure_mean hr))

theorem law_probability {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (law rate p) := by
  have := base_probability hr p
  apply CycleStationarity.law_probability (baseLaw rate p) state measurable_state
    roof measurable_roof rate
  rw [← ofReal_integral_eq_lintegral_ofReal (roof_integrable hr p)
    (Eventually.of_forall (fun sample => NNReal.coe_nonneg ((sample 0).1))),
    roof_mean hr p, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
    mul_inv_cancel₀ (show (rate : ℝ) ≠ 0 from ne_of_gt hr), ENNReal.ofReal_one]

def netInput (port : Bool) (x : Innovation) : ℝ :=
  QueueInput.routedWork port x.2 - (x.1 : ℝ)

theorem measurable_netInput (port : Bool) : Measurable (netInput port) :=
  ((measurable_of_countable (QueueInput.routedWork port)).comp measurable_snd).sub
    (measurable_coe_nnreal_real.comp measurable_fst)

theorem netInput_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    IdentDistrib (netInput port) (QueueInput.netInput port)
      (innovationLaw rate p) (QueueInput.innovationLaw (rate : ℝ) p) := by
  have hMap : (innovationLaw rate p).map
      (Prod.map ((↑) : ℝ≥0 → ℝ) id) = QueueInput.innovationLaw (rate : ℝ) p := by
    unfold innovationLaw QueueInput.innovationLaw
    rw [← Measure.map_prod_map _ _ measurable_coe_nnreal_real measurable_id,
      EquilibriumExponential.gapMeasure_map_coe hr, Measure.map_id]
  have hLaw : IdentDistrib (Prod.map ((↑) : ℝ≥0 → ℝ) id) id
      (innovationLaw rate p) (QueueInput.innovationLaw (rate : ℝ) p) :=
    ⟨(measurable_coe_nnreal_real.prodMap measurable_id).aemeasurable,
      measurable_id.aemeasurable, by rw [hMap, Measure.map_id]⟩
  exact hLaw.comp (QueueInput.measurable_netInput port)

theorem backward_drift {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ i : ℤ,
      Tendsto (Loynes.pastSum (increment port sample) i) atTop atBot := by
  have := innovation_probability hr p
  have hLaw := netInput_law hr p port
  apply QueueInput.observable_backward_drift (innovationLaw rate p) (netInput port)
    (measurable_netInput port)
  · exact hLaw.integrable_iff.mpr (QueueInput.integrable_netInput hr p port)
  · rw [hLaw.integral_eq]
    exact QueueInput.netInput_mean_neg hr p hLoad port

theorem waiting_recursion {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ i : ℤ,
      0 ≤ waiting port sample i ∧
      waiting port sample (i + 1) =
        max 0 (waiting port sample i + increment port sample i) := by
  filter_upwards [backward_drift hr p hLoad port] with sample hSample
  intro i
  have hBound := fun j => Loynes.pastSum_bounded (increment port sample) j (hSample j)
  exact ⟨Loynes.backwardWorkload_nonneg _ i (hBound i),
    Loynes.backwardWorkload_recursion _ i (hBound i) (hBound (i + 1))⟩

end ButterflyQueues.StationaryFirstLevel
