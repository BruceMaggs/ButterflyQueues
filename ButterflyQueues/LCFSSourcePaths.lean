module
public import ButterflyQueues.LCFSStationaryStack
public import ButterflyQueues.LCFSCycles

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSSourcePaths
open BilateralRenewal

/-- The first n subsequent arrivals and the initial job can clear before
the next arrival. Equality uses completion-before-arrival at a tie. -/
def Clears (arrival : ℤ → ℝ) (i : ℤ) (n : ℕ) : Prop :=
  arrival i + (n + 1 : ℕ) ≤ arrival (i + ((n + 1 : ℕ) : ℤ))

def busyCount (arrival : ℤ → ℝ) (i : ℤ) : ℕ :=
  Nat.nth (Clears arrival i) 0 + 1

def departure (arrival : ℤ → ℝ) (i : ℤ) : ℝ := arrival i + busyCount arrival i

theorem busyCount_positive (arrival : ℤ → ℝ) (i : ℤ) : 0 < busyCount arrival i := Nat.succ_pos _

theorem measurable_busyCount (i : ℤ) : Measurable (fun arrival : ℤ → ℝ => busyCount arrival i) := by
  have hPred (n : ℕ) : MeasurableSet {arrival : ℤ → ℝ | Clears arrival i n} := by
    change MeasurableSet {arrival : ℤ → ℝ |
      arrival i + ((n + 1 : ℕ) : ℝ) ≤ arrival (i + ((n + 1 : ℕ) : ℤ))}
    have hLeft : Measurable (fun arrival : ℤ → ℝ => arrival i + ((n + 1 : ℕ) : ℝ)) :=
      (measurable_pi_apply i).add_const _
    exact measurableSet_le hLeft (measurable_pi_apply (i + ((n + 1 : ℕ) : ℤ)))
  exact (BilateralSelection.measurable_nth (fun arrival : ℤ → ℝ => Clears arrival i) hPred 0).add_const 1

theorem measurable_departure (i : ℤ) : Measurable (fun arrival : ℤ → ℝ => departure arrival i) :=
  (measurable_pi_apply i).add ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_busyCount i))

theorem busyCount_translate (arrival : ℤ → ℝ) (shift : ℝ) (i : ℤ) :
    busyCount (fun j => arrival j + shift) i = busyCount arrival i := by
  unfold busyCount
  have h : Clears (fun j => arrival j + shift) i = Clears arrival i := by
    funext n
    apply propext
    unfold Clears
    constructor <;> intro h <;> linarith
  rw [h]

theorem departure_translate (arrival : ℤ → ℝ) (shift : ℝ) (i : ℤ) :
    departure (fun j => arrival j + shift) i = departure arrival i + shift := by
  simp only [departure, busyCount_translate]
  ring

theorem busyCount_relabel (arrival : ℤ → ℝ) (shift i : ℤ) :
    busyCount (fun j => arrival (j + shift)) i = busyCount arrival (i + shift) := by
  unfold busyCount
  have h : Clears (fun j => arrival (j + shift)) i = Clears arrival (i + shift) := by
    funext n
    unfold Clears
    dsimp only
    rw [show i + ((n + 1 : ℕ) : ℤ) + shift = i + shift + ((n + 1 : ℕ) : ℤ) by omega]
  rw [h]

theorem departure_relabel (arrival : ℤ → ℝ) (shift i : ℤ) :
    departure (fun j => arrival (j + shift)) i = departure arrival (i + shift) := by
  simp only [departure, busyCount_relabel]

theorem departure_gt_arrival (arrival : ℤ → ℝ) (i : ℤ) : arrival i < departure arrival i := by
  have h : (0 : ℝ) < busyCount arrival i := Nat.cast_pos.mpr (busyCount_positive arrival i)
  exact lt_add_of_pos_right _ h

theorem busyCount_spec (arrival : ℤ → ℝ) (i : ℤ) (hExists : ∃ n, Clears arrival i n) :
    departure arrival i ≤ arrival (i + (busyCount arrival i : ℤ)) ∧
      ∀ k : ℕ, 0 < k → k < busyCount arrival i → arrival (i + (k : ℤ)) < arrival i + k := by
  classical
  have hCount : busyCount arrival i = Nat.find hExists + 1 := by
    rw [busyCount, Nat.nth_zero_of_exists hExists]
  constructor
  · simpa only [departure, hCount, Clears] using Nat.find_spec hExists
  · intro k hk hkCount
    have hBefore := Nat.find_min hExists (show k - 1 < Nat.find hExists by omega)
    have hK : k - 1 + 1 = k := by omega
    rw [Clears, hK] at hBefore
    exact lt_of_not_ge hBefore

theorem busyCount_le_of_clears {arrival : ℤ → ℝ} {i : ℤ} {n : ℕ}
    (h : Clears arrival i n) : busyCount arrival i ≤ n + 1 := by
  classical
  have hExists : ∃ k, Clears arrival i k := ⟨n, h⟩
  rw [busyCount, Nat.nth_zero_of_exists hExists]
  exact Nat.add_le_add_right (Nat.find_min' hExists h) 1

theorem forwardSum_anchor (gaps : Gaps) (i : ℤ) (n : ℕ) :
    Loynes.forwardSum (fun k => 1 - (gaps (i + (k : ℤ)) : ℝ)) n =
      (n : ℝ) + anchor gaps i - anchor gaps (i + (n : ℤ)) := by
  induction n with
  | zero => simp [Loynes.forwardSum]
  | succ n ih =>
    rw [Loynes.forwardSum, Finset.sum_range_succ]
    change Loynes.forwardSum _ n + _ = _
    rw [ih, show i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 by omega, anchor_succ]
    push_cast
    ring

theorem clears_of_forward_drift (gaps : Gaps) (i : ℤ)
    (hDrift : Tendsto (Loynes.forwardSum (fun k => 1 - (gaps (i + (k : ℤ)) : ℝ))) atTop atBot) :
    ∃ n, Clears (anchor gaps) i n := by
  obtain ⟨m, hm⟩ := ((tendsto_atBot.mp hDrift) (-1)).exists
  have hPos : 0 < m := by
    by_contra h
    have hmZero : m = 0 := by omega
    simp only [hmZero, Loynes.forwardSum, Finset.range_zero, Finset.sum_empty] at hm
    linarith
  refine ⟨m - 1, ?_⟩
  have hM : m - 1 + 1 = m := by omega
  rw [Clears, hM]
  rw [forwardSum_anchor] at hm
  linarith

theorem ae_busyCount_finite {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate, ∀ i : ℤ, ∃ n, Clears (anchor gaps) i n := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have hInt : Integrable (fun gap : ℝ≥0 => 1 - (gap : ℝ)) (EquilibriumExponential.gapMeasure rate) :=
    (integrable_const (1 : ℝ)).sub (EquilibriumExponential.gapMeasure_integrable hr)
  have hMean : (∫ gap : ℝ≥0, 1 - (gap : ℝ) ∂EquilibriumExponential.gapMeasure rate) < 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) (EquilibriumExponential.gapMeasure_integrable hr),
      integral_const, probReal_univ, one_smul, EquilibriumExponential.gapMeasure_mean hr]
    have hInv : 1 < (rate : ℝ)⁻¹ := (one_lt_inv₀ (show (0 : ℝ) < rate from hr)).mpr hRate
    linarith
  rw [ae_all_iff]
  intro i
  have hAverage := QueueInput.observable_average (EquilibriumExponential.gapMeasure rate)
    (fun gap : ℝ≥0 => 1 - (gap : ℝ)) (measurable_const.sub measurable_coe_nnreal_real)
    hInt (fun k : ℕ => i + (k : ℤ)) (by
      intro a b h
      change i + (a : ℤ) = i + (b : ℤ) at h
      omega)
  filter_upwards [hAverage] with gaps hGaps
  exact clears_of_forward_drift gaps i (Loynes.drift_of_negative_average _ _ hMean hGaps)

/-- Each later arrival either starts after this lifetime or is nested
strictly inside it. These are the LCFS busy-period lifetime intervals. -/
theorem departure_nested_or_disjoint (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    {i j : ℤ} (hij : i < j) (hExists : ∃ n, Clears arrival i n) :
    departure arrival j < departure arrival i ∨ departure arrival i ≤ arrival j := by
  have hSpec := busyCount_spec arrival i hExists
  by_cases hInside : j < i + (busyCount arrival i : ℤ)
  · left
    let k := (j - i).toNat
    have hK : i + (k : ℤ) = j := by dsimp [k]; omega
    have hKPos : 0 < k := by dsimp [k]; omega
    have hKBound : k < busyCount arrival i := by omega
    have hArrival := hSpec.2 k hKPos hKBound
    rw [hK] at hArrival
    let remaining := busyCount arrival i - k
    have hRPos : 0 < remaining := by dsimp [remaining]; omega
    have hTotal : k + remaining = busyCount arrival i := by dsimp [remaining]; omega
    have hNext : j + (remaining : ℤ) = i + (busyCount arrival i : ℤ) := by omega
    have hDeadline : arrival j + (remaining : ℝ) < departure arrival i := by
      have hCast : (k : ℝ) + (remaining : ℝ) = (busyCount arrival i : ℝ) := by exact_mod_cast hTotal
      unfold departure
      linarith
    have hClear : Clears arrival j (remaining - 1) := by
      rw [Clears, show remaining - 1 + 1 = remaining by omega, hNext]
      exact hDeadline.le.trans hSpec.1
    have hCount := busyCount_le_of_clears hClear
    rw [show remaining - 1 + 1 = remaining by omega] at hCount
    have hCountReal : (busyCount arrival j : ℝ) ≤ remaining := by exact_mod_cast hCount
    change arrival j + (busyCount arrival j : ℝ) < _
    linarith
  · right
    exact hSpec.1.trans (hMono (le_of_not_gt hInside))

/-- Up to the first clearing time, the source-driven finite stack has no
idle time. This relates the future clearing formula to the actual stack
workload, rather than only to an independently defined interval family. -/
theorem run_busy_workload (arrival : ℤ → ℝ) (hMono : Monotone arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) (n : ℕ) (hn : n < busyCount arrival i) :
    ((LCFSResidualStack.run [1] (LCFSPastReset.gapsFrom arrival i) n).sum : ℝ) =
      (n : ℝ) + 1 + arrival i - arrival (i + (n : ℤ)) := by
  induction n with
  | zero => simp [LCFSResidualStack.run]
  | succ n ih =>
    rw [LCFSResidualStack.sum_run_succ, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_sub_def, ih (by omega)]
    have hGap : ((LCFSPastReset.gapsFrom arrival i n : ℝ≥0) : ℝ) =
        arrival (i + (n : ℤ) + 1) - arrival (i + (n : ℤ)) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr (hMono (by omega)))
    rw [hGap]
    have hArrival := (busyCount_spec arrival i hExists).2 (n + 1) (Nat.succ_pos n) hn
    have hIndex : i + ((n + 1 : ℕ) : ℤ) = i + (n : ℤ) + 1 := by omega
    rw [hIndex] at hArrival ⊢
    have hPos : 0 ≤ (n : ℝ) + 1 + arrival i - arrival (i + (n : ℤ)) -
        (arrival (i + (n : ℤ) + 1) - arrival (i + (n : ℤ))) := by
      push_cast at hArrival
      linarith
    rw [max_eq_left hPos]
    push_cast
    ring

/-- After the last arrival in the busy block, draining precisely the
remaining stack workload ends at the proposed departure epoch. -/
theorem busy_departure_clearance (arrival : ℤ → ℝ) (hMono : Monotone arrival) (i : ℤ)
    (hExists : ∃ n, Clears arrival i n) :
    arrival (i + ((busyCount arrival i - 1 : ℕ) : ℤ)) +
      ((LCFSResidualStack.run [1] (LCFSPastReset.gapsFrom arrival i)
        (busyCount arrival i - 1)).sum : ℝ) = departure arrival i := by
  have hPos := busyCount_positive arrival i
  rw [run_busy_workload arrival hMono i hExists _ (by omega)]
  have hCount : ((busyCount arrival i - 1 : ℕ) : ℝ) + 1 = (busyCount arrival i : ℝ) := by
    exact_mod_cast (show busyCount arrival i - 1 + 1 = busyCount arrival i by omega)
  unfold departure
  linarith

def records (pair : Gaps × ℝ) : Measure LCFSCycles.Event :=
  Measure.sum (fun i : ℤ => Measure.dirac
    (anchor pair.1 i - pair.2, departure (anchor pair.1) i - pair.2))

theorem measurable_records : Measurable records :=
  FiniteCounting.measurable_sum _ (fun i => Measure.measurable_dirac.comp
    ((((measurable_anchor i).comp measurable_fst).sub measurable_snd).prodMk
      (((measurable_departure i).comp (measurable_pi_iff.mpr
        (fun j => (measurable_anchor j).comp measurable_fst))).sub measurable_snd)))

theorem records_phase (gaps : Gaps) (t h : ℝ) :
    records (gaps, t + h) = LCFSCycles.moveOrigin h (records (gaps, t)) := by
  rw [records, LCFSCycles.moveOrigin, records,
    Measure.map_sum (LCFSCycles.measurable_moveEvent h).aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_dirac' (LCFSCycles.measurable_moveEvent h)]
  congr 1
  dsimp [LCFSCycles.moveEvent]
  congr 1 <;> ring

theorem records_cycle (gaps : Gaps) (t : ℝ) :
    records (gaps, t + roof gaps) = records (advance gaps, t) := by
  have hA : anchor (advance gaps) = fun j => anchor gaps (j + 1) + -(roof gaps) := by
    funext j
    simpa only [sub_eq_add_neg] using LCFSStationaryStack.anchor_advance gaps j
  have hPoint (i : ℤ) :
      (anchor (advance gaps) i - t, departure (anchor (advance gaps)) i - t) =
        (anchor gaps (i + 1) - (t + roof gaps), departure (anchor gaps) (i + 1) - (t + roof gaps)) := by
    rw [hA, departure_translate, departure_relabel]
    dsimp only
    congr 1 <;> ring
  unfold records
  simp_rw [hPoint]
  exact (Measure.sum_comp_equiv (Equiv.addRight (1 : ℤ))
    (fun i : ℤ => Measure.dirac (anchor gaps i - (t + roof gaps),
      departure (anchor gaps) i - (t + roof gaps)))).symm

theorem records_arrivals (pair : Gaps × ℝ) :
    LCFSCycles.arrivalProcess (records pair) = BilateralRenewal.state pair := by
  rw [LCFSCycles.arrivalProcess, records, Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [Measure.map_dirac' measurable_fst]
  rfl

def law (rate : ℝ≥0) : Measure (Measure LCFSCycles.Event) :=
  CycleStationarity.law (EquilibriumExponential.gapProcessLaw rate) records roof rate

theorem law_probability {rate : ℝ≥0} (hr : 0 < rate) : IsProbabilityMeasure (law rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  apply CycleStationarity.law_probability _ records measurable_records roof measurable_roof rate
  rw [EquilibriumExponential.roof_lintegral hr, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
    mul_inv_cancel₀ (show (rate : ℝ) ≠ 0 from ne_of_gt hr), ENNReal.ofReal_one]

theorem law_stationary {rate : ℝ≥0} (hr : 0 < rate) (h : ℝ) :
    MeasurePreserving (LCFSCycles.moveOrigin h) (law rate) (law rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  exact ⟨LCFSCycles.measurable_moveOrigin h, CycleStationarity.law_stationary _ roof measurable_roof roof_nonneg
    advance (EquilibriumExponential.advance_preserving hr) records measurable_records
    LCFSCycles.moveOrigin LCFSCycles.measurable_moveOrigin LCFSCycles.moveOrigin_inverse
    records_phase records_cycle rate h⟩

theorem law_arrival_marginal {rate : ℝ≥0} (hr : 0 < rate) :
    (law rate).map LCFSCycles.arrivalProcess = EquilibriumExponential.sourceLaw rate := by
  unfold law CycleStationarity.law CycleStationarity.window
  rw [Measure.map_smul _ LCFSCycles.measurable_arrivalProcess.aemeasurable,
    Measure.map_map LCFSCycles.measurable_arrivalProcess measurable_records]
  rw [show LCFSCycles.arrivalProcess ∘ records = BilateralRenewal.state from funext records_arrivals,
    EquilibriumExponential.sourceLaw, ite_eq_right (ne_of_gt hr)]
  rfl

/-- Both observables use the same original equilibrium source sample. -/
abbrev JointObservation := Measure LCFSCycles.Event × (ℝ → LCFSResidualStack.State)

def jointObserve (pair : Gaps × ℝ) : JointObservation :=
  (records pair, (LCFSStationaryStack.observe pair).2)

theorem measurable_jointObserve : Measurable jointObserve :=
  measurable_records.prodMk (measurable_snd.comp LCFSStationaryStack.measurable_observe)

def jointLaw (rate : ℝ≥0) : Measure JointObservation :=
  (PoissonOriginCalibration.samplingLaw rate).map jointObserve

theorem jointLaw_probability {rate : ℝ≥0} (hr : 0 < rate) : IsProbabilityMeasure (jointLaw rate) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  unfold jointLaw
  infer_instance

theorem samplingLaw_map_records (rate : ℝ≥0) :
    (PoissonOriginCalibration.samplingLaw rate).map records = law rate := by
  rw [PoissonOriginCalibration.samplingLaw, Measure.map_smul _ measurable_records.aemeasurable]
  rfl

theorem jointLaw_path_marginal (rate : ℝ≥0) : (jointLaw rate).map Prod.fst = law rate := by
  rw [jointLaw, Measure.map_map measurable_fst measurable_jointObserve]
  exact samplingLaw_map_records rate

def forgetDepartures (observation : JointObservation) : LCFSStationaryStack.Observation :=
  (LCFSCycles.arrivalProcess observation.1, observation.2)

theorem measurable_forgetDepartures : Measurable forgetDepartures :=
  (LCFSCycles.measurable_arrivalProcess.comp measurable_fst).prodMk measurable_snd

/-- Forgetting the proposed departure marks recovers exactly the previously
constructed stationary source/residual-stack joint law. This does not
identify the law with `LCFSCycles.pathLaw`. -/
theorem jointLaw_stack_source_marginal (rate : ℝ≥0) :
    (jointLaw rate).map forgetDepartures = LCFSStationaryStack.law rate := by
  rw [jointLaw, Measure.map_map measurable_forgetDepartures measurable_jointObserve]
  have hForget : forgetDepartures ∘ jointObserve = LCFSStationaryStack.observe := by
    funext pair
    apply Prod.ext
    · exact records_arrivals pair
    · rfl
  rw [hForget]
  exact LCFSStationaryStack.samplingLaw_map_observe rate

def jointMove (h : ℝ) (observation : JointObservation) : JointObservation :=
  (LCFSCycles.moveOrigin h observation.1, fun t => observation.2 (t + h))

theorem measurable_jointMove (h : ℝ) : Measurable (jointMove h) :=
  ((LCFSCycles.measurable_moveOrigin h).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr (fun t => (measurable_pi_apply (t + h)).comp measurable_snd))

theorem jointMove_inverse (h : ℝ) (observation : JointObservation) :
    jointMove h (jointMove (-h) observation) = observation := by
  apply Prod.ext
  · exact LCFSCycles.moveOrigin_inverse h _
  · funext t
    change observation.2 (t + h + -h) = observation.2 t
    exact congrArg observation.2 (by ring)

theorem jointObserve_phase (gaps : Gaps) (t h : ℝ) :
    jointObserve (gaps, t + h) = jointMove h (jointObserve (gaps, t)) := by
  apply Prod.ext
  · exact records_phase gaps t h
  · exact congrArg (fun observation : LCFSStationaryStack.Observation => observation.2)
      (LCFSStationaryStack.observe_phase gaps t h)

theorem jointObserve_cycle (gaps : Gaps) (t : ℝ) :
    jointObserve (gaps, t + roof gaps) = jointObserve (advance gaps, t) := by
  apply Prod.ext
  · exact records_cycle gaps t
  · exact congrArg (fun observation : LCFSStationaryStack.Observation => observation.2)
      (LCFSStationaryStack.observe_cycle gaps t)

theorem jointLaw_eq_cycle (rate : ℝ≥0) : jointLaw rate =
    CycleStationarity.law (EquilibriumExponential.gapProcessLaw rate) jointObserve roof rate := by
  rw [jointLaw, PoissonOriginCalibration.samplingLaw,
    Measure.map_smul _ measurable_jointObserve.aemeasurable]
  rfl

theorem jointLaw_stationary {rate : ℝ≥0} (hr : 0 < rate) (h : ℝ) :
    MeasurePreserving (jointMove h) (jointLaw rate) (jointLaw rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  refine ⟨measurable_jointMove h, ?_⟩
  rw [jointLaw_eq_cycle]
  exact CycleStationarity.law_stationary _ roof measurable_roof roof_nonneg
    advance (EquilibriumExponential.advance_preserving hr) jointObserve measurable_jointObserve
    jointMove measurable_jointMove jointMove_inverse jointObserve_phase jointObserve_cycle rate h

/-- Under the actual equilibrium source sample, every proposed lifetime
uses a genuine finite first clearing time, simultaneously for all jobs. -/
theorem ae_sampling_busyCount_finite {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ i : ℤ,
      departure (anchor pair.1) i ≤ anchor pair.1 (i + (busyCount (anchor pair.1) i : ℤ)) ∧
        ∀ k : ℕ, 0 < k → k < busyCount (anchor pair.1) i →
          anchor pair.1 (i + (k : ℤ)) < anchor pair.1 i + k := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (ae_busyCount_finite hr hRate)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  filter_upwards [hScaled] with pair hPair
  intro i
  exact busyCount_spec _ _ (hPair i)

end ButterflyQueues.LCFSSourcePaths
