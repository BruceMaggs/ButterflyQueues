module
public import ButterflyQueues.LCFSEventIteration
public import ButterflyQueues.LCFSSourcePaths

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTermination
open LCFSResidualStack LCFSEventIteration

abbrev Raw := Sample Queue.History
abbrev Tracked := Raw × ℕ

def done (sample : Raw) : Prop := sample.1.1 ∈ Queue.terminal

def next (sample : Raw) : Raw := by
  classical
  exact if done sample then sample else if sample.2 < Queue.threshold sample.1.1 then
    eventMap Queue.threshold Queue.complete Queue.arrive true sample
  else eventMap Queue.threshold Queue.complete Queue.arrive false sample

def trackedNext (state : Tracked) : Tracked := by
  classical
  exact if done state.1 then state else if state.1.2 < Queue.threshold state.1.1.1 then
    (next state.1, state.2 + 1) else (next state.1, state.2)

theorem trackedNext_fst (state : Tracked) : (trackedNext state).1 = next state.1 := by
  unfold trackedNext next
  split_ifs <;> rfl

def initial (tail : Tail) (gap : ℝ) : Tracked := (((Queue.initial, tail), gap), 0)
def rank (N : ℕ) (state : Tracked) : ℕ :=
  2 * (N - 1 - state.2) + state.1.1.1.1.length

theorem drop_work (stack : State) :
    ((stack.drop 1).sum : ℝ) + LCFSClockRestart.serviceThreshold stack = (stack.sum : ℝ) := by
  cases stack with
  | nil => change (0 : ℝ) + 0 = 0; ring
  | cons r rest =>
    simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons,
      LCFSClockRestart.serviceThreshold, List.getElem?_cons_zero, Option.getD_some, NNReal.coe_add]
    ring

theorem arrival_work (stack : State) (gap : ℝ) (hg : 0 ≤ gap)
    (hb : gap < LCFSClockRestart.serviceThreshold stack) :
    ((LCFSClockRestart.arrivalUpdate (stack, gap)).sum : ℝ) + gap = 1 + (stack.sum : ℝ) := by
  cases stack with
  | nil => simp only [LCFSClockRestart.serviceThreshold, List.getElem?_nil, Option.getD_none, NNReal.coe_zero] at hb; linarith
  | cons r rest =>
    have hGap : Real.toNNReal gap ≤ r := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hg]
      exact hb.le
    rw [LCFSClockRestart.preemption_stack hg hb]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero,
      List.sum_cons, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sub hGap, Real.coe_toNNReal _ hg]
    ring

theorem arrival_length (stack : State) (gap : ℝ) (hg : 0 ≤ gap)
    (hb : gap < LCFSClockRestart.serviceThreshold stack) :
    (LCFSClockRestart.arrivalUpdate (stack, gap)).length = stack.length + 1 := by
  cases stack with
  | nil => simp only [LCFSClockRestart.serviceThreshold, List.getElem?_nil, Option.getD_none, NNReal.coe_zero] at hb; linarith
  | cons r rest => rw [LCFSClockRestart.preemption_stack hg hb]; simp

theorem head_le_work (stack : State) : LCFSClockRestart.serviceThreshold stack ≤ (stack.sum : ℝ) := by
  have h := drop_work stack
  have hNonneg : (0 : ℝ) ≤ (stack.drop 1).sum := NNReal.coe_nonneg _
  linarith

structure Good (tail : Tail) (gap : ℝ) (N : ℕ) (state : Tracked) : Prop where
  arrived_lt : state.2 < N
  positive : ∀ r ∈ state.1.1.1.1, 0 < r
  gap_nonneg : 0 ≤ state.1.2
  unused : ∀ k, state.1.1.2 k = tail (state.2 + k)
  deadline : state.1.1.1.2.1 + state.1.2 = gap + ∑ k ∈ Finset.range state.2, tail k
  work : ((state.1.1.1.1).sum : ℝ) + state.1.1.1.2.1 = 1 + (state.2 : ℝ)

theorem good_initial (tail : Tail) (gap : ℝ) (N : ℕ) (hN : 0 < N) (hg : 0 ≤ gap) :
    Good tail gap N (initial tail gap) := by
  constructor
  · exact hN
  · simp [initial, Queue.initial]
  · exact hg
  · intro k; simp [initial]
  · simp [initial, Queue.initial]
  · simp [initial, Queue.initial]

theorem good_next (tail : Tail) (gap : ℝ) (N : ℕ)
    (hTail : ∀ k, 0 ≤ tail k)
    (hLarge : (N : ℝ) ≤ gap + ∑ k ∈ Finset.range (N - 1), tail k)
    (state : Tracked) (h : Good tail gap N state) : Good tail gap N (trackedNext state) := by
  classical
  rcases state with ⟨⟨⟨history, future⟩, clock⟩, arrived⟩
  rcases history with ⟨stack, time, events⟩
  have hUnused0 (k : ℕ) : future k = tail (arrived + k) := h.unused k
  have hDeadline0 : time + clock = gap + ∑ k ∈ Finset.range arrived, tail k := h.deadline
  by_cases hDone : done (((stack, time, events), future), clock)
  · simpa only [trackedNext, hDone, ↓reduceIte] using h
  · by_cases hArrival : clock < LCFSClockRestart.serviceThreshold stack
    · have hCount : arrived + 1 < N := by
        by_contra hNot
        have hEq : arrived = N - 1 := by have := h.arrived_lt; omega
        have hWork := h.work
        have hDeadline := h.deadline
        change (stack.sum : ℝ) + time = 1 + (arrived : ℝ) at hWork
        change time + clock = gap + ∑ k ∈ Finset.range arrived, tail k at hDeadline
        have hNReal : 1 + (arrived : ℝ) = N := by exact_mod_cast (show 1 + arrived = N by have := h.arrived_lt; omega)
        rw [hEq] at hDeadline
        have hHead := head_le_work stack
        linarith
      have hPositive : ∀ r ∈ LCFSClockRestart.arrivalUpdate (stack, clock), 0 < r := by
        intro r hr
        rcases List.mem_cons.mp hr with hr | hr
        · subst r; exact zero_lt_one
        · exact LCFSPastReset.serve_positive h.positive _ r hr
      have hUnused : ∀ k, future (k + 1) = tail (arrived + 1 + k) := by
        intro k
        rw [hUnused0]
        congr 1
        omega
      have hDeadline : (time + clock) + future 0 = gap + ∑ k ∈ Finset.range (arrived + 1), tail k := by
        rw [Finset.sum_range_succ, hUnused0 0, Nat.add_zero]
        linarith [hDeadline0]
      have hWork : ((LCFSClockRestart.arrivalUpdate (stack, clock)).sum : ℝ) + (time + clock) =
          1 + ((arrived + 1 : ℕ) : ℝ) := by
        have hw := arrival_work stack clock h.gap_nonneg hArrival
        have hOld := h.work
        change (stack.sum : ℝ) + time = 1 + (arrived : ℝ) at hOld
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      simp only [trackedNext, next, hDone, Queue.threshold, hArrival, ↓reduceIte,
        eventMap, arrivalStep, swapLast, Function.comp_apply]
      refine ⟨hCount, hPositive, ?_, hUnused, hDeadline, hWork⟩
      rw [hUnused0 0]
      exact hTail _
    · have hClock : 0 ≤ clock - LCFSClockRestart.serviceThreshold stack := sub_nonneg.mpr (le_of_not_gt hArrival)
      have hPositive : ∀ r ∈ stack.drop 1, 0 < r := fun r hr => h.positive r (List.mem_of_mem_drop hr)
      have hDeadline : (time + LCFSClockRestart.serviceThreshold stack) +
          (clock - LCFSClockRestart.serviceThreshold stack) = gap + ∑ k ∈ Finset.range arrived, tail k := by
        have hd := h.deadline
        change time + clock = _ at hd
        linarith
      have hWork : ((stack.drop 1).sum : ℝ) + (time + LCFSClockRestart.serviceThreshold stack) = 1 + (arrived : ℝ) := by
        have hw := drop_work stack
        have hOld := h.work
        change (stack.sum : ℝ) + time = _ at hOld
        linarith
      simp only [trackedNext, next, hDone, Queue.threshold, hArrival, ↓reduceIte,
        eventMap]
      exact ⟨h.arrived_lt, hPositive, hClock, h.unused, hDeadline, hWork⟩

theorem rank_decreases (tail : Tail) (gap : ℝ) (N : ℕ)
    (hTail : ∀ k, 0 ≤ tail k)
    (hLarge : (N : ℝ) ≤ gap + ∑ k ∈ Finset.range (N - 1), tail k)
    (state : Tracked) (h : Good tail gap N state) (hDone : ¬done state.1) :
    rank N (trackedNext state) < rank N state := by
  classical
  rcases state with ⟨⟨⟨history, future⟩, clock⟩, arrived⟩
  rcases history with ⟨stack, time, events⟩
  by_cases hArrival : clock < LCFSClockRestart.serviceThreshold stack
  · have hCount := (good_next tail gap N hTail hLarge _ h).arrived_lt
    simp only [trackedNext, hDone, Queue.threshold, hArrival, ↓reduceIte] at hCount
    have hLen := arrival_length stack clock h.gap_nonneg hArrival
    simp only [rank, trackedNext, next, hDone, Queue.threshold, hArrival, ↓reduceIte,
      eventMap, arrivalStep, swapLast, Function.comp_apply, Queue.arrive]
    rw [hLen]
    omega
  · have hNot : stack.length ≠ 0 := hDone
    simp only [rank, trackedNext, next, hDone, Queue.threshold, hArrival, ↓reduceIte,
      eventMap, Bool.false_eq_true, completeStep, Queue.complete, List.length_drop]
    omega

theorem terminates_of_good (tail : Tail) (gap : ℝ) (N : ℕ)
    (hTail : ∀ k, 0 ≤ tail k)
    (hLarge : (N : ℝ) ≤ gap + ∑ k ∈ Finset.range (N - 1), tail k)
    (state : Tracked) (h : Good tail gap N state) :
    ∃ n : ℕ, done ((trackedNext^[n]) state).1 := by
  have hAll : ∀ k : ℕ, ∀ s : Tracked, rank N s = k → Good tail gap N s →
      ∃ n : ℕ, done ((trackedNext^[n]) s).1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s hRank hs
      by_cases hDone : done s.1
      · exact ⟨0, hDone⟩
      · have hLess : rank N (trackedNext s) < k := by
          rw [← hRank]
          exact rank_decreases tail gap N hTail hLarge s hs hDone
        obtain ⟨n, hn⟩ := ih _ hLess (trackedNext s) rfl (good_next tail gap N hTail hLarge s hs)
        exact ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩
  exact hAll _ state rfl h

theorem tracked_iterate_fst (state : Tracked) (n : ℕ) :
    ((trackedNext^[n]) state).1 = (next^[n]) state.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', trackedNext_fst, ih]

theorem terminates_of_clearing_bound (tail : Tail) (gap : ℝ) (N : ℕ)
    (hN : 0 < N) (hg : 0 ≤ gap) (hTail : ∀ k, 0 ≤ tail k)
    (hLarge : (N : ℝ) ≤ gap + ∑ k ∈ Finset.range (N - 1), tail k) :
    ∃ n : ℕ, done ((next^[n]) ((Queue.initial, tail), gap)) := by
  obtain ⟨n, hn⟩ := terminates_of_good tail gap N hTail hLarge (initial tail gap)
    (good_initial tail gap N hN hg)
  rw [tracked_iterate_fst] at hn
  exact ⟨n, hn⟩

theorem measurableSet_done : MeasurableSet {sample : Raw | done sample} :=
  Queue.measurableSet_terminal.preimage measurable_fst.fst

theorem measurable_next : Measurable next := by
  have hThreshold : Measurable (fun sample : Raw => Queue.threshold sample.1.1) :=
    Queue.measurable_threshold.comp measurable_fst.fst
  have hArrival : Measurable (eventMap Queue.threshold Queue.complete Queue.arrive true) := by
    change Measurable (fun sample : Raw =>
      ((Queue.arrive (sample.1.1, sample.2), fun k : ℕ => sample.1.2 (k + 1)), sample.1.2 0))
    exact ((Queue.measurable_arrive.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_pi_iff.mpr (fun k => (measurable_pi_apply (k + 1)).comp measurable_fst.snd))).prodMk
        ((measurable_pi_apply 0).comp measurable_fst.snd)
  have hComplete : Measurable (eventMap Queue.threshold Queue.complete Queue.arrive false) := by
    change Measurable (fun sample : Raw =>
      ((Queue.complete sample.1.1, sample.1.2), sample.2 - Queue.threshold sample.1.1))
    exact ((Queue.measurable_complete.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (measurable_snd.sub hThreshold)
  exact Measurable.ite measurableSet_done measurable_id
    (Measurable.ite (measurableSet_lt measurable_snd hThreshold) hArrival hComplete)

theorem measurableSet_terminates : MeasurableSet {sample : Raw | ∃ n : ℕ, done ((next^[n]) sample)} := by
  have h (n : ℕ) : MeasurableSet {sample : Raw | done ((next^[n]) sample)} :=
    measurableSet_done.preimage (measurable_next.iterate n)
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion h

theorem ae_tail_clearing {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    ∀ᵐ tail ∂tailLaw rate, (∀ k, 0 ≤ tail k) ∧
      ∀ gap : ℝ, ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ gap + ∑ k ∈ Finset.range (N - 1), tail k := by
  have := isProbabilityMeasure_expMeasure hr
  have hInt : Integrable (fun x : ℝ => 1 - x) (expMeasure rate) :=
    (integrable_const (1 : ℝ)).sub (QueueInput.integrable_expMeasure_id hr)
  have hMean : (∫ x : ℝ, 1 - x ∂expMeasure rate) < 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) (QueueInput.integrable_expMeasure_id hr),
      integral_const, probReal_univ, one_smul, QueueInput.integral_expMeasure_id hr]
    have hInv : 1 < rate⁻¹ := (one_lt_inv₀ hr).mpr hRate
    linarith
  have hObs (i : ℕ) : IdentDistrib (fun tail : Tail => 1 - tail i) (fun x : ℝ => 1 - x)
      (tailLaw rate) (expMeasure rate) := by
    have hEval := measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure rate) i
    have hId : IdentDistrib (fun tail : Tail => tail i) id (tailLaw rate) (expMeasure rate) :=
      ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
        by rw [Measure.map_id]; exact hEval.map_eq⟩
    exact hId.comp (measurable_const.sub measurable_id)
  have hAll : iIndepFun (fun i : ℕ => fun tail : Tail => 1 - tail i) (tailLaw rate) :=
    iIndepFun_infinitePi (fun _ => measurable_const.sub measurable_id)
  have hZeroInt : Integrable (fun tail : Tail => 1 - tail 0) (tailLaw rate) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure rate) 0).integrable_comp_of_integrable hInt
  have hDrift := Loynes.forward_drift_of_iid (fun i : ℕ => fun tail : Tail => 1 - tail i) hZeroInt
    (fun i j hij => hAll.indepFun hij) (fun i => (hObs i).trans (hObs 0).symm)
    (by rw [(hObs 0).integral_eq]; exact hMean)
  have hPositive : ∀ᵐ tail ∂tailLaw rate, ∀ k, 0 < tail k := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure rate) k).quasiMeasurePreserving.ae
      (QueueInput.expMeasure_ae_pos hr)
  filter_upwards [hDrift, hPositive] with tail hDrift hPositive
  refine ⟨fun k => (hPositive k).le, ?_⟩
  intro gap
  obtain ⟨m, hm⟩ := ((tendsto_atBot.mp hDrift) (gap - 1)).exists
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  simp only [Loynes.forwardSum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hm
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linarith

theorem source_initial_eq (rate : ℝ) (hr : 0 < rate) :
    source rate (Measure.dirac Queue.initial) =
      ((tailLaw rate).prod (expMeasure rate)).map (fun pair : Tail × ℝ => ((Queue.initial, pair.1), pair.2)) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  unfold source
  rw [Measure.dirac_prod]
  have h := Measure.map_prod_map (tailLaw rate) (expMeasure rate)
    (measurable_const.prodMk measurable_id : Measurable (fun tail : Tail => (Queue.initial, tail))) measurable_id
  rw [Measure.map_id] at h
  exact h

/-- Almost-sure finite return to an empty stack for the actual deterministic
chronological event explorer started by a unit job with exponential input.
No termination certificate or conditional-independence premise is assumed. -/
theorem ae_terminates {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    ∀ᵐ sample ∂source rate (Measure.dirac Queue.initial), ∃ n : ℕ, done ((next^[n]) sample) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  rw [source_initial_eq rate hr]
  apply (ae_map_iff (by fun_prop) measurableSet_terminates).mpr
  have hTail := (measurePreserving_fst (μ := tailLaw rate) (ν := expMeasure rate)).quasiMeasurePreserving.ae
    (ae_tail_clearing hr hRate)
  have hGap := (measurePreserving_snd (μ := tailLaw rate) (ν := expMeasure rate)).quasiMeasurePreserving.ae
    (QueueInput.expMeasure_ae_pos hr)
  filter_upwards [hTail, hGap] with pair hTail hGap
  obtain ⟨N, hN, hLarge⟩ := hTail.2 pair.2
  exact terminates_of_clearing_bound pair.1 pair.2 N hN hGap.le hTail.1 hLarge

def sourceTail (gaps : BilateralRenewal.Gaps) : Tail := fun k => (gaps ((k : ℤ) + 1) : ℝ)
def sourceSample (gaps : BilateralRenewal.Gaps) : Raw := ((Queue.initial, sourceTail gaps), (gaps 0 : ℝ))

theorem source_epoch (gaps : BilateralRenewal.Gaps) (n : ℕ) :
    BilateralRenewal.anchor gaps ((n + 1 : ℕ) : ℤ) =
      (gaps 0 : ℝ) + ∑ k ∈ Finset.range n, sourceTail gaps k := by
  rw [BilateralRenewal.anchor_nat, Finset.sum_range_succ']
  unfold sourceTail
  rw [add_comm]
  congr 1

theorem good_iterate (tail : Tail) (gap : ℝ) (N : ℕ)
    (hN : 0 < N) (hg : 0 ≤ gap) (hTail : ∀ k, 0 ≤ tail k)
    (hLarge : (N : ℝ) ≤ gap + ∑ k ∈ Finset.range (N - 1), tail k) (n : ℕ) :
    Good tail gap N ((trackedNext^[n]) (initial tail gap)) := by
  induction n with
  | zero => exact good_initial tail gap N hN hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact good_next tail gap N hTail hLarge _ ih

theorem source_clearing_bound (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    ((LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0 : ℕ) : ℝ) ≤
      (gaps 0 : ℝ) + ∑ k ∈ Finset.range (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0 - 1), sourceTail gaps k := by
  let N := LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0
  have hPos : 0 < N := LCFSSourcePaths.busyCount_positive _ _
  have h := (LCFSSourcePaths.busyCount_spec _ _ hExists).1
  simp only [LCFSSourcePaths.departure, BilateralRenewal.anchor_zero, zero_add] at h
  have hEpoch := source_epoch gaps (N - 1)
  rw [show N - 1 + 1 = N by omega] at hEpoch
  change (N : ℝ) ≤ _
  rw [← hEpoch]
  exact h

/-- At every possible terminating event, the event explorer's time agrees
exactly with the first-clearing departure formula used by the source-driven
marked-path construction. This is a pathwise agreement, not equality merely
of expected durations or of source marginals. -/
theorem terminal_time_eq_source (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n)
    (n : ℕ) (hDone : done ((next^[n]) (sourceSample gaps))) :
    ((next^[n]) (sourceSample gaps)).1.1.2.1 = LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) 0 := by
  let N := LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0
  let state := (trackedNext^[n]) (initial (sourceTail gaps) (gaps 0 : ℝ))
  have hGood : Good (sourceTail gaps) (gaps 0 : ℝ) N state :=
    good_iterate _ _ N (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _)
      (fun k => NNReal.coe_nonneg _) (source_clearing_bound gaps hExists) n
  have hProjection : state.1 = (next^[n]) (sourceSample gaps) := tracked_iterate_fst _ n
  have hNil : state.1.1.1.1 = [] := by
    apply List.length_eq_zero_iff.mp
    change done state.1
    rw [hProjection]
    exact hDone
  have hTime := hGood.work
  rw [hNil, List.sum_nil, NNReal.coe_zero, zero_add] at hTime
  have hDeadline := hGood.deadline
  have hGap := hGood.gap_nonneg
  have hClear : LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 state.2 := by
    rw [LCFSSourcePaths.Clears, BilateralRenewal.anchor_zero, zero_add, zero_add, source_epoch]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hLower := LCFSSourcePaths.busyCount_le_of_clears hClear
  have hUpper := hGood.arrived_lt
  have hCount : state.2 + 1 = N := by omega
  have hTimeFinal : state.1.1.1.2.1 = (N : ℝ) := by
    have hCountReal : (state.2 : ℝ) + 1 = N := by exact_mod_cast hCount
    linarith
  rw [← hProjection, hTimeFinal]
  simp only [LCFSSourcePaths.departure, BilateralRenewal.anchor_zero, zero_add]
  rfl

theorem source_busy_terminates (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    ∃ n : ℕ, done ((next^[n]) (sourceSample gaps)) ∧
      ((next^[n]) (sourceSample gaps)).1.1.2.1 = LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) 0 := by
  obtain ⟨n, hn⟩ := terminates_of_clearing_bound (sourceTail gaps) (gaps 0 : ℝ)
    (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0)
    (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _) (fun k => NNReal.coe_nonneg _)
    (source_clearing_bound gaps hExists)
  exact ⟨n, hn, terminal_time_eq_source gaps hExists n hn⟩

theorem ae_source_busy_agreement {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate, ∃ n : ℕ,
      done ((next^[n]) (sourceSample gaps)) ∧
        ((next^[n]) (sourceSample gaps)).1.1.2.1 = LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) 0 := by
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hGaps
  exact source_busy_terminates gaps (hGaps 0)

def returnIndex (sample : Raw) : ℕ := Nat.nth (fun n : ℕ => done ((next^[n]) sample)) 0
def returned (sample : Raw) : Raw := (next^[returnIndex sample]) sample

theorem measurable_returnIndex : Measurable returnIndex :=
  BilateralSelection.measurable_nth _ (fun n => measurableSet_done.preimage (measurable_next.iterate n)) 0

theorem measurable_returned : Measurable returned :=
  FiniteListSpace.measurable_eval (fun sample : Raw => fun n : ℕ => (next^[n]) sample)
    (fun n => measurable_next.iterate n) returnIndex measurable_returnIndex

theorem returnIndex_spec {sample : Raw} (h : ∃ n : ℕ, done ((next^[n]) sample)) :
    done (returned sample) ∧ ∀ n < returnIndex sample, ¬done ((next^[n]) sample) := by
  classical
  have hIndex : returnIndex sample = Nat.find h := Nat.nth_zero_of_exists h
  constructor
  · unfold returned
    rw [hIndex]
    exact Nat.find_spec h
  · intro n hn
    rw [hIndex] at hn
    exact Nat.find_min h hn

/-- Probability law of the actual returned sample, obtained by stopping the
deterministic explorer on the original source sample. No sum-of-branches
identification is assumed in this definition. -/
def returnedLaw (rate : ℝ) : Measure Raw :=
  (source rate (Measure.dirac Queue.initial)).map returned

theorem returnedLaw_probability {rate : ℝ} (hr : 0 < rate) : IsProbabilityMeasure (returnedLaw rate) := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have : IsProbabilityMeasure (source rate (Measure.dirac Queue.initial)) := by unfold source; infer_instance
  unfold returnedLaw
  infer_instance

theorem returnedLaw_ae_done {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    ∀ᵐ sample ∂returnedLaw rate, done sample := by
  unfold returnedLaw
  apply (ae_map_iff measurable_returned.aemeasurable measurableSet_done).mpr
  filter_upwards [ae_terminates hr hRate] with sample hs
  exact (returnIndex_spec hs).1

theorem returned_source_time (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    (returned (sourceSample gaps)).1.1.2.1 = LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) 0 := by
  have hTerminates := (source_busy_terminates gaps hExists)
  obtain ⟨n, hn, _⟩ := hTerminates
  exact terminal_time_eq_source gaps hExists (returnIndex (sourceSample gaps))
    (returnIndex_spec ⟨n, hn⟩).1

/-- The busy explorer is driven by exactly the real exponential gaps of
the original bilateral source, not by a separately postulated clock law. -/
theorem sourceSample_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving sourceSample (EquilibriumExponential.gapProcessLaw rate)
      (source (rate : ℝ) (Measure.dirac Queue.initial)) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (tailLaw (rate : ℝ)) := by unfold tailLaw; infer_instance
  have hNat : MeasurePreserving (fun gaps : BilateralRenewal.Gaps => fun n : ℕ => gaps (n : ℤ))
      (EquilibriumExponential.gapProcessLaw rate)
      (Measure.infinitePi (fun _ : ℕ => EquilibriumExponential.gapMeasure rate)) := by
    refine ⟨measurable_pi_iff.mpr (fun n => measurable_pi_apply (n : ℤ)), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => EquilibriumExponential.gapMeasure rate)
      (fun a b h => Int.ofNat_injective h)
  have hReal : MeasurePreserving (fun gaps : ℕ → ℝ≥0 => fun n : ℕ => (gaps n : ℝ))
      (Measure.infinitePi (fun _ : ℕ => EquilibriumExponential.gapMeasure rate)) (tailLaw (rate : ℝ)) := by
    refine ⟨measurable_pi_iff.mpr (fun n => measurable_coe_nnreal_real.comp (measurable_pi_apply n)), ?_⟩
    unfold tailLaw
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_coe_nnreal_real)]
    simp_rw [EquilibriumExponential.gapMeasure_map_coe hr]
  have hHead := LCFSClockRestart.head_tail_preserving (expMeasure (rate : ℝ))
  have hSwap := Measure.measurePreserving_swap (μ := expMeasure (rate : ℝ)) (ν := tailLaw (rate : ℝ))
  have hInsert : MeasurePreserving (fun pair : Tail × ℝ => ((Queue.initial, pair.1), pair.2))
      ((tailLaw (rate : ℝ)).prod (expMeasure (rate : ℝ)))
      (source (rate : ℝ) (Measure.dirac Queue.initial)) :=
    ⟨(measurable_const.prodMk measurable_fst).prodMk measurable_snd, (source_initial_eq _ hr).symm⟩
  convert hInsert.comp (hSwap.comp (hHead.comp (hReal.comp hNat))) using 1
  funext gaps
  unfold sourceSample sourceTail
  congr 2

theorem returnedLaw_from_source {rate : ℝ≥0} (hr : 0 < rate) :
    (EquilibriumExponential.gapProcessLaw rate).map (returned ∘ sourceSample) = returnedLaw (rate : ℝ) := by
  rw [← Measure.map_map measurable_returned (sourceSample_preserving hr).measurable,
    (sourceSample_preserving hr).map_eq]
  rfl

/-- Equality of the complete duration distributions, obtained from the
pathwise agreement on the original source sample, rather than from
matching means. -/
theorem returned_duration_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (returnedLaw (rate : ℝ)).map (fun sample : Raw => sample.1.1.2.1) =
      (EquilibriumExponential.gapProcessLaw rate).map
        (fun gaps => LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) 0) := by
  rw [← returnedLaw_from_source hr, Measure.map_map measurable_fst.fst.snd.fst
    (measurable_returned.comp (sourceSample_preserving hr).measurable)]
  apply Measure.map_congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hGaps
  exact returned_source_time gaps (hGaps 0)

end ButterflyQueues.LCFSTermination
