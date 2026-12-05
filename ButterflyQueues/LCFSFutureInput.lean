module
public import ButterflyQueues.ExponentialStationaryGenerator

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSFutureInput
open BilateralRenewal ExponentialStationaryGenerator LCFSResidualStack

abbrev Past := {i : ℤ // i ≤ 0} → ℝ≥0
abbrev Future := {i : ℤ // 0 < i} → ℝ≥0

def past (array : Gaps) : Past := fun i => array i
def future (array : Gaps) : Future := fun i => array i

def pastGaps (input : Past) : Gaps := fun i => if h : i < 0 then input ⟨i, h.le⟩ else 0

theorem measurable_pastGaps : Measurable pastGaps := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i < 0
  · simpa only [pastGaps, hi, ↓reduceDIte] using
      (measurable_pi_apply (⟨i, hi.le⟩ : {i : ℤ // i ≤ 0}))
  · simpa only [pastGaps, hi, ↓reduceDIte] using
      (measurable_const : Measurable (fun _ : Past => (0 : ℝ≥0)))

def pastState (input : Past) : State :=
  serve (input ⟨0, le_rfl⟩) (LCFSPastReset.stack (anchor (pastGaps input)) 0)

theorem measurable_pastState : Measurable pastState :=
  measurable_serve.comp ((measurable_pi_apply (⟨0, le_rfl⟩ : {i : ℤ // i ≤ 0})).prodMk
    ((LCFSPastReset.measurable_stack 0).comp
      ((measurable_pi_iff.mpr measurable_anchor).comp measurable_pastGaps)))

theorem anchor_past_congr {gaps other : Gaps} (h : ∀ j < 0, gaps j = other j)
    (i : ℤ) (hi : i ≤ 0) : anchor gaps i = anchor other i := by
  cases i with
  | ofNat n =>
    change (n : ℤ) ≤ 0 at hi
    have hn : n = 0 := by omega
    subst n
    rfl
  | negSucc n =>
    change -(∑ k ∈ Finset.range (n + 1), (gaps (-1 - (k : ℤ)) : ℝ)) =
      -(∑ k ∈ Finset.range (n + 1), (other (-1 - (k : ℤ)) : ℝ))
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [h _ (by omega)]

/-- The complete stationary residual stack is a measurable function of
past innovations and the origin age alone. -/
theorem current_sample_eq_pastState (array : Gaps) (hResidual : 0 < array 1) :
    LCFSStationaryStack.current (sample array).1 (sample array).2 = pastState (past array) := by
  have hBracket : LCFSStationaryStack.Bracket (sample array).1 (sample array).2 0 := by
    constructor
    · simp only [anchor_zero, sample_phase]
      exact NNReal.coe_nonneg _
    · have hOne : anchor (sample array).1 1 = ((sample array).1 0 : ℝ) := by
        simpa only [zero_add, anchor_zero] using anchor_succ (sample array).1 0
      rw [show (0 : ℤ) + 1 = 1 by omega, hOne, sample_gap_zero, sample_phase, NNReal.coe_add]
      exact lt_add_of_pos_right _ (show (0 : ℝ) < array 1 from hResidual)
  rw [LCFSStationaryStack.current_eq hBracket, anchor_zero, sub_zero, sample_phase, Real.toNNReal_coe]
  have hAnchor : ∀ i ≤ (0 : ℤ),
      anchor (sample array).1 i = anchor (pastGaps (past array)) i :=
    anchor_past_congr (fun j hj => by
      rw [sample_gap_nonzero array j (by omega)]
      simp only [pastGaps, hj, ↓reduceDIte, past, ↓reduceIte])
  rw [LCFSPastReset.stack_past_congr 0 hAnchor]
  rfl

def futureTime (input : Future) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (input ⟨(k : ℤ) + 1, by omega⟩ : ℝ)

def futureProcess (input : Future) : Measure ℝ :=
  Measure.sum (fun n : ℕ => Measure.dirac (futureTime input n))

theorem measurable_futureTime (n : ℕ) : Measurable (fun input => futureTime input n) :=
  Finset.measurable_sum _ (fun k _ => measurable_coe_nnreal_real.comp
    (measurable_pi_apply (⟨(k : ℤ) + 1, by omega⟩ : {i : ℤ // 0 < i})))

theorem measurable_futureProcess : Measurable futureProcess :=
  FiniteCounting.measurable_sum _ (fun n => Measure.measurable_dirac.comp (measurable_futureTime n))

theorem futureTime_pos (input : Future) (hResidual : 0 < input ⟨1, by omega⟩) (n : ℕ) :
    0 < futureTime input n := by
  have hTerm := Finset.single_le_sum (fun (k : ℕ) (_ : k ∈ Finset.range (n + 1)) =>
    NNReal.coe_nonneg (input ⟨(k : ℤ) + 1, by omega⟩)) (Finset.mem_range.mpr (Nat.succ_pos n))
  exact (show (0 : ℝ) < input ⟨1, by omega⟩ from hResidual).trans_le hTerm

theorem anchor_sample_future (array : Gaps) (n : ℕ) :
    anchor (sample array).1 ((n : ℤ) + 1) - (sample array).2 = futureTime (future array) n := by
  induction n with
  | zero =>
    have hOne := anchor_succ (sample array).1 0
    simpa [futureTime, future, sample_phase, sample_gap_zero, NNReal.coe_add] using
      congrArg (fun x : ℝ => x - (array 0 : ℝ)) hOne
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 by omega, anchor_succ,
      sample_gap_nonzero array ((n : ℤ) + 1) (by omega), ite_eq_right (by omega)]
    unfold futureTime at ih ⊢
    rw [Finset.sum_range_succ]
    simp only [future, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-- The complete future arrival measure is a measurable function of the
independent future innovations, simultaneously with the causal state identity. -/
theorem future_sample_eq (array : Gaps) (hResidual : 0 < array 1) :
    PoissonDeparture.future (BilateralRenewal.state (sample array)) = futureProcess (future array) := by
  classical
  unfold PoissonDeparture.future BilateralRenewal.state
  rw [Measure.restrict_sum _ measurableSet_Ioi]
  rw [PacketFuture.sum_int_of_nonpositive_zero _ (fun i hi => ?_)]
  · apply congrArg Measure.sum
    funext n
    rw [anchor_sample_future, restrict_dirac' measurableSet_Ioi]
    have hp : futureTime (future array) n ∈ Set.Ioi 0 := futureTime_pos _ hResidual n
    simp only [hp, ↓reduceIte]
  · have hBefore : anchor (sample array).1 i - (sample array).2 ≤ 0 := by
      have h := anchor_monotone (sample array).1 hi
      rw [anchor_zero] at h
      rw [sample_phase]
      linarith [NNReal.coe_nonneg (array 0)]
    rw [restrict_dirac' measurableSet_Ioi]
    simp only [Set.mem_Ioi, not_lt.mpr hBefore, ↓reduceIte]

theorem past_future_independent {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun past future (EquilibriumExponential.gapProcessLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have hAll : iIndepFun (fun i : ℤ => fun array : Gaps => array i)
      (EquilibriumExponential.gapProcessLaw rate) := iIndepFun_infinitePi (fun _ => measurable_id)
  exact hAll.indepFun_set {i : ℤ | i ≤ 0} {i : ℤ | 0 < i}
    (Set.disjoint_left.mpr (fun i hi hj => by
      change i ≤ 0 at hi
      change 0 < i at hj
      omega)) (fun i => measurable_pi_apply i)

/-- Full causal-state/future-input independence on the explicit iid source
generator, rather than independence only of its population or workload. -/
theorem generator_future_input {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun (fun array => LCFSStationaryStack.current (sample array).1 (sample array).2)
      (fun array => PoissonDeparture.future (BilateralRenewal.state (sample array)))
      (EquilibriumExponential.gapProcessLaw rate) := by
  have hi := (past_future_independent hr).comp measurable_pastState measurable_futureProcess
  apply hi.congr
  · filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
    exact (current_sample_eq_pastState array (by exact_mod_cast hp 1)).symm
  · filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
    exact (future_sample_eq array (by exact_mod_cast hp 1)).symm

/-- The actual source-driven stationary queue's entire residual stack is
independent of its complete future arrival point process. -/
theorem stationary_future_input {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun (fun pair : Gaps × ℝ => LCFSStationaryStack.current pair.1 pair.2)
      (PoissonDeparture.future ∘ BilateralRenewal.state)
      (PoissonOriginCalibration.samplingLaw rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hState : Measurable (fun pair : Gaps × ℝ => LCFSStationaryStack.current pair.1 pair.2) :=
    LCFSStationaryStack.measurable_current
  have hFuture : Measurable (PoissonDeparture.future ∘ BilateralRenewal.state) :=
    PoissonDeparture.measurable_future.comp BilateralRenewal.measurable_state
  have hPair : Measurable (fun pair : Gaps × ℝ =>
      (LCFSStationaryStack.current pair.1 pair.2, PoissonDeparture.future (BilateralRenewal.state pair))) :=
    hState.prodMk hFuture
  have hIdent : IdentDistrib
      (fun array => (LCFSStationaryStack.current (sample array).1 (sample array).2,
        PoissonDeparture.future (BilateralRenewal.state (sample array))))
      (fun pair : Gaps × ℝ => (LCFSStationaryStack.current pair.1 pair.2,
        PoissonDeparture.future (BilateralRenewal.state pair)))
      (EquilibriumExponential.gapProcessLaw rate) (PoissonOriginCalibration.samplingLaw rate) := by
    refine ⟨((hState.prodMk hFuture).comp measurable_sample).aemeasurable,
      (hState.prodMk hFuture).aemeasurable, ?_⟩
    change (EquilibriumExponential.gapProcessLaw rate).map
      ((fun pair : Gaps × ℝ => (LCFSStationaryStack.current pair.1 pair.2,
        PoissonDeparture.future (BilateralRenewal.state pair))) ∘ sample) = _
    rw [← Measure.map_map hPair measurable_sample, (sample_preserving hr).map_eq]
  exact indepFun_of_identDistrib_pair (generator_future_input hr) hIdent
/-- The same full-state independence on the joint stationary state and
packet-path space consumed by the queue interface. -/
theorem joint_future_input {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun (fun observation : LCFSSourcePaths.JointObservation => observation.2 0)
      (fun observation => PoissonDeparture.future (LCFSCycles.arrivalProcess observation.1))
      (LCFSSourcePaths.jointLaw rate) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have := LCFSSourcePaths.jointLaw_probability hr
  let f : LCFSSourcePaths.JointObservation → State × Measure ℝ := fun observation =>
    (observation.2 0, PoissonDeparture.future (LCFSCycles.arrivalProcess observation.1))
  have hf : Measurable f := ((measurable_pi_apply (0 : ℝ)).comp measurable_snd).prodMk
    (PoissonDeparture.measurable_future.comp (LCFSCycles.measurable_arrivalProcess.comp measurable_fst))
  have hComp : f ∘ LCFSSourcePaths.jointObserve = fun pair : Gaps × ℝ =>
      (LCFSStationaryStack.current pair.1 pair.2, PoissonDeparture.future (BilateralRenewal.state pair)) := by
    funext pair
    simp [f, Function.comp_def, LCFSSourcePaths.jointObserve, LCFSSourcePaths.records_arrivals, LCFSStationaryStack.observe]
  have hIdent : IdentDistrib
      (fun pair : Gaps × ℝ =>
        (LCFSStationaryStack.current pair.1 pair.2, PoissonDeparture.future (BilateralRenewal.state pair))) f
      (PoissonOriginCalibration.samplingLaw rate) (LCFSSourcePaths.jointLaw rate) := by
    rw [← hComp]
    refine ⟨(hf.comp LCFSSourcePaths.measurable_jointObserve).aemeasurable, hf.aemeasurable, ?_⟩
    rw [← Measure.map_map hf LCFSSourcePaths.measurable_jointObserve]
    rfl
  exact indepFun_of_identDistrib_pair (stationary_future_input hr) hIdent
end ButterflyQueues.LCFSFutureInput
