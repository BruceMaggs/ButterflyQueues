module
public import ButterflyQueues.RoutedFifo
public import ButterflyQueues.StationaryFirstLevel
public import ButterflyQueues.RoutingInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace ButterflyQueues.FirstLevelDepartureStreams
open StationaryFirstLevel

def marks (sample : Sample) : ℤ → Bool := fun i => (sample i).2
noncomputable def arrival (sample : Sample) (phase : ℝ) : ℤ → ℝ :=
  fun i => BilateralRenewal.anchor (gaps sample) i - phase

theorem anchor_pastSum (sample : Sample) (i : ℤ) (n : ℕ) :
    BilateralRenewal.anchor (gaps sample) (i - (n : ℤ)) =
      BilateralRenewal.anchor (gaps sample) i -
        Loynes.pastSum (fun j => ((sample j).1 : ℝ)) i n := by
  induction n with
  | zero => simp [Loynes.pastSum]
  | succ n ih =>
    simp only [Loynes.pastSum, Finset.sum_range_succ] at ih ⊢
    have hStep := BilateralRenewal.anchor_succ (gaps sample) (i - 1 - (n : ℤ))
    rw [show i - 1 - (n : ℤ) + 1 = i - (n : ℤ) by omega,
      show i - 1 - (n : ℤ) = i - ((n + 1 : ℕ) : ℤ) by omega] at hStep
    change BilateralRenewal.anchor (gaps sample) (i - (n : ℤ)) =
      BilateralRenewal.anchor (gaps sample) (i - ((n + 1 : ℕ) : ℤ)) +
        ((sample (i - ((n + 1 : ℕ) : ℤ))).1 : ℝ) at hStep
    rw [show i - 1 - (n : ℤ) = i - ((n + 1 : ℕ) : ℤ) by omega]
    linarith

theorem integrable_gap {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    Integrable (fun x : Innovation => (x.1 : ℝ)) (innovationLaw rate p) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  exact (measurePreserving_fst (μ := EquilibriumExponential.gapMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (EquilibriumExponential.gapMeasure_integrable hr)

theorem integral_gap {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    ∫ x : Innovation, (x.1 : ℝ) ∂innovationLaw rate p = (rate : ℝ)⁻¹ := by
  have := innovation_probability hr p
  have h := (QueueInput.observable_law (innovationLaw rate p)
    (fun x : Innovation => (x.1 : ℝ))
    (measurable_coe_nnreal_real.comp measurable_fst) 0).integral_eq
  exact h.symm.trans (roof_mean hr p)

theorem integrable_work {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    Integrable (fun x : Innovation => QueueInput.routedWork port x.2) (innovationLaw rate p) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  exact (measurePreserving_snd (μ := EquilibriumExponential.gapMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (integrable_bernoulliMeasure true false p (QueueInput.routedWork port))

theorem integral_work {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    ∫ x : Innovation, QueueInput.routedWork port x.2 ∂innovationLaw rate p =
      QueueInput.portProbability p port := by
  have := EquilibriumExponential.gapMeasure_probability hr
  change (∫ x : Innovation, QueueInput.routedWork port x.2
    ∂(EquilibriumExponential.gapMeasure rate).prod (bernoulliMeasure true false p)) = _
  rw [integral_fun_snd]
  simp [measureReal_def, QueueInput.integral_routedWork]

theorem backward_arrival_average {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ phase : ℝ, ∀ i : ℤ,
      Tendsto (fun n : ℕ => arrival sample phase (i - (n : ℤ)) / (n : ℝ))
        atTop (𝓝 (-(rate : ℝ)⁻¹)) := by
  have := innovation_probability hr p
  have hAll : ∀ᵐ sample ∂baseLaw rate p, ∀ i : ℤ,
      Tendsto (fun n : ℕ => Loynes.pastSum (fun j => ((sample j).1 : ℝ)) i n / (n : ℝ))
        atTop (𝓝 (rate : ℝ)⁻¹) := by
    rw [ae_all_iff]
    intro i
    have h := QueueInput.observable_average (innovationLaw rate p)
      (fun x : Innovation => (x.1 : ℝ)) (measurable_coe_nnreal_real.comp measurable_fst)
      (integrable_gap hr p) (fun n : ℕ => i - 1 - (n : ℤ)) (by
        intro a b h; change i - 1 - (a : ℤ) = i - 1 - (b : ℤ) at h; omega)
    rw [integral_gap hr p] at h
    exact h
  filter_upwards [hAll] with sample hSample
  intro phase i
  have hZero : Tendsto (fun n : ℕ =>
      (BilateralRenewal.anchor (gaps sample) i - phase) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hZero.sub (hSample i)
  simp only [zero_sub] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (BilateralRenewal.anchor (gaps sample) i - phase) / (n : ℝ) -
    Loynes.pastSum (fun j => ((sample j).1 : ℝ)) i n / (n : ℝ) =
      arrival sample phase (i - (n : ℤ)) / (n : ℝ)
  rw [arrival, anchor_pastSum]
  ring

theorem forward_arrival_unbounded {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ phase : ℝ,
      Tendsto (fun n : ℕ => arrival sample phase (n : ℤ)) atTop atTop := by
  have := innovation_probability hr p
  have h := QueueInput.observable_average (innovationLaw rate p)
    (fun x : Innovation => (x.1 : ℝ)) (measurable_coe_nnreal_real.comp measurable_fst)
    (integrable_gap hr p) (fun n : ℕ => (n : ℤ)) (by
      intro a b h; change (a : ℤ) = (b : ℤ) at h; exact_mod_cast h)
  rw [integral_gap hr p] at h
  filter_upwards [h] with sample hSample
  intro phase
  have hPositive : 0 < (rate : ℝ)⁻¹ := inv_pos.mpr hr
  have hLimit := hSample.pos_mul_atTop hPositive
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hSum : Tendsto (fun n : ℕ => BilateralRenewal.anchor (gaps sample) (n : ℤ)) atTop atTop := by
    apply hLimit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    rfl
  apply tendsto_atTop.mpr
  intro bound
  filter_upwards [(tendsto_atTop.mp hSum) (bound + phase)] with n hn
  change bound ≤ BilateralRenewal.anchor (gaps sample) (n : ℤ) - phase
  linarith

theorem backward_work_average {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ i : ℤ,
      Tendsto (fun n : ℕ => Loynes.pastSum (RoutedFifo.work (marks sample) port) i n / (n : ℝ))
        atTop (𝓝 (QueueInput.portProbability p port)) := by
  have := innovation_probability hr p
  rw [ae_all_iff]
  intro i
  have h := QueueInput.observable_average (innovationLaw rate p)
    (fun x : Innovation => QueueInput.routedWork port x.2)
    ((measurable_of_countable (QueueInput.routedWork port)).comp measurable_snd)
    (integrable_work hr p port)
    (fun n : ℕ => i - 1 - (n : ℤ)) (by
      intro a b h; change i - 1 - (a : ℤ) = i - 1 - (b : ℤ) at h; omega)
  rw [integral_work hr p port] at h
  exact h

theorem routing_density {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool)
    (direction : Bool) :
    ∀ᵐ sample ∂baseLaw rate p,
      Tendsto (fun n : ℕ => (Nat.count (fun k => marks sample
        (if direction then (k : ℤ) else -1 - (k : ℤ)) = port) n : ℝ) / (n : ℝ))
        atTop (𝓝 (QueueInput.portProbability p port)) := by
  have := innovation_probability hr p
  have h := QueueInput.observable_average (innovationLaw rate p)
    (fun x : Innovation => QueueInput.routedWork port x.2)
    ((measurable_of_countable (QueueInput.routedWork port)).comp measurable_snd)
    (integrable_work hr p port)
    (fun k : ℕ => if direction then (k : ℤ) else -1 - (k : ℤ)) (by
      intro a b h; cases direction <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega)
  rw [integral_work hr p port] at h
  simpa only [QueueInput.routing_count_eq_work, marks, baseLaw] using h

noncomputable def indexedDeparture (sample : Sample) (phase : ℝ) (port : Bool) : ℤ → ℝ :=
  RoutedFifo.selectedDeparture (arrival sample phase) (marks sample) port

theorem measurable_indexedDeparture (port : Bool) (i : ℤ) :
    Measurable (fun pair : Sample × ℝ => indexedDeparture pair.1 pair.2 port i) := by
  apply RoutedFifo.measurable_selectedDeparture
  · intro j
    exact (((BilateralRenewal.measurable_anchor j).comp measurable_gaps).comp measurable_fst).sub
      measurable_snd
  · intro j
    exact ((measurable_pi_apply j).comp measurable_fst).snd

theorem port_positive (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (port : Bool) :
    0 < QueueInput.portProbability p port := by
  cases port <;> simp only [QueueInput.portProbability, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem port_load {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    QueueInput.portProbability p port < (rate : ℝ)⁻¹ := by
  have h := QueueInput.port_load_lt_one (show 0 ≤ (rate : ℝ) from hr.le) p hLoad port
  rw [← one_div]
  apply (lt_div_iff₀ (show 0 < (rate : ℝ) from hr)).mpr
  nlinarith

theorem regular_departures {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ phase : ℝ, ∃ stream : TwoSidedMerge.Stream,
      stream.time = indexedDeparture sample phase port ∧
      ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
        atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
  filter_upwards [backward_arrival_average hr p, forward_arrival_unbounded hr p,
    backward_work_average hr p port, routing_density hr p port true,
    routing_density hr p port false] with sample hArrival hFuture hWork hForward hBackward
  intro phase
  have hPositive := port_positive p hp hp' port
  have hPortLoad := port_load hr p hLoad port
  have hRec : BilateralSelection.Recurs (marks sample) port :=
    ⟨routing_infinite_of_density _ _ hPositive hForward,
      routing_infinite_of_density _ _ hPositive hBackward⟩
  refine ⟨RoutedFifo.departureStream (arrival sample phase) (marks sample) port
    (rate : ℝ)⁻¹ (QueueInput.portProbability p port) hPositive hPortLoad
    (hArrival phase) hWork hRec hBackward (hFuture phase), rfl, ?_⟩
  exact RoutedFifo.selectedDeparture_past_average _ _ _ _ _ hPositive hPortLoad
    (hArrival phase) hWork hRec hBackward

theorem increment_eq (sample : Sample) (phase : ℝ) (port : Bool) :
    RoutedFifo.increment (arrival sample phase) (marks sample) port =
      StationaryFirstLevel.increment port sample := by
  funext i
  unfold RoutedFifo.increment RoutedFifo.work arrival marks StationaryFirstLevel.increment
  rw [BilateralRenewal.anchor_succ]
  unfold gaps
  ring

theorem departure_eq_epoch (sample : Sample) (phase : ℝ) (port : Bool)
    (hStable : ∀ i : ℤ, Tendsto (Loynes.pastSum
      (StationaryFirstLevel.increment port sample) i) atTop atBot) (i : ℤ) :
    RoutedFifo.departure (arrival sample phase) (marks sample) port i =
      MarkedCampbell.departureEpoch
        (BilateralRenewal.anchor (gaps sample) i - phase, duration port sample i) := by
  have hW := Loynes.backwardWorkload_nonneg _ i (Loynes.pastSum_bounded _ i (hStable i))
  unfold RoutedFifo.departure RoutedFifo.waiting
  rw [increment_eq]
  unfold MarkedCampbell.departureEpoch duration waiting
  rw [Real.coe_toNNReal _ (by linarith)]
  change (BilateralRenewal.anchor (gaps sample) i - phase) +
    Loynes.backwardWorkload (StationaryFirstLevel.increment port sample) i + 1 =
      (BilateralRenewal.anchor (gaps sample) i - phase) +
        (Loynes.backwardWorkload (StationaryFirstLevel.increment port sample) i + 1)
  ring

/-- The new enumeration represents the previously constructed departure measure,
rather than a different queue with the same rates. -/
theorem countingMeasure_eq_output (sample : Sample) (phase : ℝ) (port : Bool)
    (hRec : BilateralSelection.Recurs (marks sample) port)
    (hStable : ∀ i : ℤ, Tendsto (Loynes.pastSum
      (StationaryFirstLevel.increment port sample) i) atTop atBot) :
    (Measure.sum (fun i => Measure.dirac (indexedDeparture sample phase port i))) =
      (state (sample, phase) port).map MarkedCampbell.departureEpoch := by
  change Measure.sum (fun i => Measure.dirac (RoutedFifo.departure
    (arrival sample phase) (marks sample) port
      (BilateralSelection.index (marks sample) port i))) = _
  trans Measure.sum (fun i => if marks sample i = port then
    Measure.dirac (RoutedFifo.departure (arrival sample phase) (marks sample) port i) else 0)
  · exact BilateralSelection.sum_selected (marks sample) port hRec
      (fun i => Measure.dirac (RoutedFifo.departure (arrival sample phase) (marks sample) port i))
  unfold state MarkedCampbell.countingMeasure
  rw [Measure.map_sum MarkedCampbell.measurable_departureEpoch.aemeasurable]
  apply congrArg Measure.sum
  funext i
  by_cases hMark : (sample i).2 = port
  · simp only [marks, hMark, ↓reduceIte, packets, MarkedCampbell.eventMeasure,
      Sum.elim_inr, Measure.map_dirac' MarkedCampbell.measurable_departureEpoch]
    rw [departure_eq_epoch sample phase port hStable i]
  · simp [marks, hMark, packets, MarkedCampbell.eventMeasure]

noncomputable def samplingLaw (rate : ℝ≥0) (p : unitInterval) : Measure (Sample × ℝ) :=
  (rate : ℝ≥0∞) • ((baseLaw rate p).prod volume).restrict
    (CycleStationarity.strip (fun _ => 0) roof)

theorem samplingLaw_map_state {rate : ℝ≥0} (_hr : 0 < rate) (p : unitInterval) :
    (samplingLaw rate p).map state = law rate p := by
  rw [samplingLaw, Measure.map_smul _ measurable_state.aemeasurable]
  rfl

theorem samplingLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (samplingLaw rate p) := by
  have hMap : IsProbabilityMeasure ((samplingLaw rate p).map state) := by
    rw [samplingLaw_map_state hr p]
    exact law_probability hr p
  exact Measure.isProbabilityMeasure_of_map measurable_state.aemeasurable

theorem ae_sampling_of_base {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (property : Sample × ℝ → Prop)
    (hProperty : ∀ᵐ sample ∂baseLaw rate p, ∀ phase : ℝ, property (sample, phase)) :
    ∀ᵐ pair ∂samplingLaw rate p, property pair := by
  have := base_probability hr p
  have hProduct : ∀ᵐ pair ∂(baseLaw rate p).prod (volume : Measure ℝ), property pair := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := baseLaw rate p) (ν := (volume : Measure ℝ))).ae hProperty] with pair hPair
    exact hPair pair.2
  exact Measure.ae_smul_measure (ae_restrict_of_ae hProduct) (rate : ℝ≥0∞)

theorem regular_stationary_departures {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    ∀ᵐ pair ∂samplingLaw rate p, ∃ stream : TwoSidedMerge.Stream,
      stream.time = indexedDeparture pair.1 pair.2 port ∧
      TwoSidedMerge.countingMeasure stream =
        (state pair port).map MarkedCampbell.departureEpoch ∧
      ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
        atTop (𝓝 (-((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) := by
  apply ae_sampling_of_base hr p
  filter_upwards [regular_departures hr p hp hp' hLoad port, backward_drift hr p hLoad port,
    routing_density hr p port true, routing_density hr p port false]
    with sample hRegular hStable hForward hBackward
  intro phase
  obtain ⟨stream, hTime, hRate⟩ := hRegular phase
  have hPositive := port_positive p hp hp' port
  have hRec : BilateralSelection.Recurs (marks sample) port :=
    ⟨routing_infinite_of_density _ _ hPositive hForward,
      routing_infinite_of_density _ _ hPositive hBackward⟩
  refine ⟨stream, hTime, ?_, hRate⟩
  change Measure.sum (fun i => Measure.dirac (stream.time i)) = _
  rw [hTime]
  exact countingMeasure_eq_output sample phase port hRec hStable

end ButterflyQueues.FirstLevelDepartureStreams
