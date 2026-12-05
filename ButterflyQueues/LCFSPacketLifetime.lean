module
public import ButterflyQueues.LCFSPacketParser
public import ButterflyQueues.LCFSChildRelabel

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSPacketLifetime
open LCFSEventIteration LCFSPacketParser LCFSResidualStack

/-- Prefix work plus elapsed time identifies the arrival and the number
of jobs in each currently unfinished packet's busy block. -/
def WorkMatches (count time : ℝ) : List Pending → LCFSResidualStack.State → Prop
  | [], [] => True
  | packet :: pending, residual :: stack =>
      (residual : ℝ) + time = packet.2 + count - packet.1 ∧
        WorkMatches count (time + residual) pending stack
  | _, _ => False

theorem work_shift (count time shift : ℝ) (pending : List Pending)
    (stack : LCFSResidualStack.State) (h : WorkMatches count time pending stack) :
    WorkMatches (count + shift) (time + shift) pending stack := by
  induction pending generalizing time stack with
  | nil => cases stack <;> exact h
  | cons p pending ih =>
    cases stack with
    | nil => exact h
    | cons r stack =>
      constructor
      · have he := h.1
        linarith
      · have ht := ih (time + r) stack h.2
        convert ht using 1 <;> ring

theorem time_le_deadline (count time : ℝ) (pending : List Pending)
    (stack : LCFSResidualStack.State) (h : WorkMatches count time pending stack)
    (packet : Pending) (hp : packet ∈ pending) :
    time ≤ packet.2 + count - packet.1 := by
  induction pending generalizing time stack with
  | nil => simp at hp
  | cons p pending ih =>
    cases stack with
    | nil => exact False.elim h
    | cons r stack =>
      rcases List.mem_cons.mp hp with hp | hp
      · subst packet
        have he := h.1
        have hr := NNReal.coe_nonneg r
        linarith
      · have ht := ih (time + r) stack h.2 hp
        have hr := NNReal.coe_nonneg r
        linarith

theorem preemption_before_deadlines (count time gap : ℝ) (pending : List Pending)
    (r : ℝ≥0) (stack : LCFSResidualStack.State)
    (h : WorkMatches count time pending (r :: stack)) (hg : gap < (r : ℝ))
    (packet : Pending) (hp : packet ∈ pending) :
    time + gap < packet.2 + count - packet.1 := by
  cases pending with
  | nil => exact False.elim h
  | cons p pending =>
    rcases List.mem_cons.mp hp with hp | hp
    · subst packet; have he := h.1; linarith
    · have ht := time_le_deadline count (time + r) pending stack h.2 packet hp
      linarith

theorem work_arrival (count : ℕ) (time gap : ℝ) (packet : Pending) (pending : List Pending)
    (r : ℝ≥0) (stack : LCFSResidualStack.State)
    (h : WorkMatches count time (packet :: pending) (r :: stack))
    (hg : 0 ≤ gap) (hr : gap < (r : ℝ)) :
    WorkMatches (count + 1 : ℕ) (time + gap)
      ((count, time + gap) :: packet :: pending) (1 :: (r - Real.toNNReal gap) :: stack) := by
  have hLe : Real.toNNReal gap ≤ r := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hg]
    exact hr.le
  constructor
  · simp only [NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    ring
  · constructor
    · simp only [NNReal.coe_sub hLe, Real.coe_toNNReal _ hg, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
      have he := h.1
      linarith
    · have ht := work_shift (count : ℝ) (time + r) 1 pending stack h.2
      convert ht using 1 <;>
        simp only [NNReal.coe_sub hLe, Real.coe_toNNReal _ hg, NNReal.coe_one, Nat.cast_add, Nat.cast_one] <;> ring

def NoClear (arrival : ℤ → ℝ) (id count : ℕ) : Prop :=
  ∀ k : ℕ, id < k → k < count →
    arrival (k : ℤ) < arrival (id : ℤ) + (k : ℝ) - id

theorem departure_eq_of_boundary (arrival : ℤ → ℝ) (id count : ℕ) (hId : id < count)
    (hPast : NoClear arrival id count)
    (hNext : arrival (id : ℤ) + (count : ℝ) - id ≤ arrival (count : ℤ)) :
    LCFSSourcePaths.departure arrival (id : ℤ) = arrival (id : ℤ) + (count : ℝ) - id := by
  have hN : count - id - 1 + 1 = count - id := by omega
  have hIndex : (id : ℤ) + ((count - id : ℕ) : ℤ) = (count : ℤ) := by omega
  have hReal : ((count - id : ℕ) : ℝ) = (count : ℝ) - id := by
    exact Nat.cast_sub (by omega)
  have hClear : LCFSSourcePaths.Clears arrival (id : ℤ) (count - id - 1) := by
    unfold LCFSSourcePaths.Clears
    rw [hN, hIndex, hReal]
    linarith
  have hLe := LCFSSourcePaths.busyCount_le_of_clears hClear
  have hNotLt : ¬ LCFSSourcePaths.busyCount arrival (id : ℤ) < count - id := by
    intro hLt
    let N := LCFSSourcePaths.busyCount arrival (id : ℤ)
    have hPos : 0 < N := LCFSSourcePaths.busyCount_positive _ _
    have hBefore := hPast (id + N) (by omega) (by omega)
    have hStop := (LCFSSourcePaths.busyCount_spec arrival (id : ℤ) ⟨_, hClear⟩).1
    change arrival (id : ℤ) + (N : ℝ) ≤ arrival ((id : ℤ) + (N : ℤ)) at hStop
    push_cast at hBefore
    linarith
  have hEq : LCFSSourcePaths.busyCount arrival (id : ℤ) = count - id := by omega
  unfold LCFSSourcePaths.departure
  rw [hEq, hReal]
  ring

structure Invariant (arrival : ℤ → ℝ) (history : Queue.History) : Prop where
  work : WorkMatches (ofHistory history).1 history.2.1 (ofHistory history).2.1 history.1
  noClear : ∀ packet ∈ (ofHistory history).2.1,
    NoClear arrival packet.1 (ofHistory history).1
  completed : ∀ packet ∈ (ofHistory history).2.2,
    packet.2.2 = LCFSSourcePaths.departure arrival (packet.1 : ℤ)

theorem invariant_initial (arrival : ℤ → ℝ) : Invariant arrival Queue.initial := by
  constructor
  · change (1 : ℝ) + 0 = 0 + (1 : ℕ) - (0 : ℕ) ∧ True
    norm_num
  · intro packet hp
    change packet ∈ [(0, (0 : ℝ))] at hp
    simp only [List.mem_singleton] at hp
    subst packet
    intro k hk hk'
    change k < 1 at hk'
    omega
  · intro packet hp
    change packet ∈ ([] : List Packet) at hp
    simp at hp

theorem invariant_next (arrival : ℤ → ℝ) (sample : LCFSTermination.Raw)
    (h : Invariant arrival sample.1.1)
    (hFaithful : FaithfulArrivals (fun id => arrival (id : ℤ)) (ofHistory sample.1.1))
    (hEpoch : sample.1.1.2.1 + sample.2 = arrival ((ofHistory sample.1.1).1 : ℤ))
    (hGap : 0 ≤ sample.2) : Invariant arrival (LCFSTermination.next sample).1.1 := by
  classical
  by_cases hd : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, hd, ↓reduceIte] using h
  · have hStack : sample.1.1.1 ≠ [] := by
      intro he
      exact hd (by change sample.1.1.1.length = 0; rw [he]; rfl)
    obtain ⟨r, stack, hs⟩ := List.exists_cons_of_ne_nil hStack
    have hPending : (ofHistory sample.1.1).2.1 ≠ [] := by
      intro he
      have hw := h.work
      rw [he, hs] at hw
      exact hw
    obtain ⟨packet, pending, hp⟩ := List.exists_cons_of_ne_nil hPending
    have hw := h.work
    rw [hs, hp] at hw
    have hArrival : ∀ p ∈ packet :: pending, p.2 = arrival (p.1 : ℤ) := by
      rw [← hp]; exact hFaithful.1
    by_cases ha : sample.2 < Queue.threshold sample.1.1
    · have hr : sample.2 < (r : ℝ) := by
        simpa only [Queue.threshold, hs, LCFSClockRestart.serviceThreshold,
          List.getElem?_cons_zero, Option.getD_some] using ha
      have hNewStack : (LCFSTermination.next sample).1.1.1 =
          1 :: (r - Real.toNNReal sample.2) :: stack := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap, arrivalStep,
          swapLast, Function.comp_apply, Queue.arrive]
        rw [LCFSClockRestart.preemption_stack hGap ha, hs]
        rfl
      have hTime : (LCFSTermination.next sample).1.1.2.1 = sample.1.1.2.1 + sample.2 := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap, arrivalStep,
          swapLast, Function.comp_apply, Queue.arrive]
      have hParsed := next_arrival sample hd ha
      rw [consume_arrival] at hParsed
      constructor
      · rw [hParsed, hTime, hNewStack, hp]
        exact work_arrival _ _ _ _ _ _ _ hw hGap hr
      · rw [hParsed, hp]
        intro p hMem
        rcases List.mem_cons.mp hMem with hMem | hMem
        · subst p; intro k hk hk'; omega
        · have hOld := h.noClear p (by rw [hp]; exact hMem)
          intro k hk hk'
          by_cases hkOld : k < (ofHistory sample.1.1).1
          · exact hOld k hk hkOld
          · have hkEq : k = (ofHistory sample.1.1).1 := by omega
            subst k
            have hBefore := preemption_before_deadlines _ _ _ _ _ _ hw hr p hMem
            rw [hArrival p hMem, hEpoch] at hBefore
            exact hBefore
      · rw [hParsed]
        exact h.completed
    · have hParsed' : ofHistory (LCFSTermination.next sample).1.1 =
          ((ofHistory sample.1.1).1, pending,
            (packet.1, packet.2, sample.1.1.2.1 + (r : ℝ)) :: (ofHistory sample.1.1).2.2) := by
        rw [next_completion sample hd ha]
        unfold consume
        rw [hp]
        simp only [Bool.false_eq_true, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero, List.getElem?_cons_zero, Option.getD_some]
        simp only [Queue.threshold, hs, LCFSClockRestart.serviceThreshold,
          List.getElem?_cons_zero, Option.getD_some]
      have hNot : ¬ sample.2 < (r : ℝ) := by
        simpa only [Queue.threshold, hs, LCFSClockRestart.serviceThreshold,
          List.getElem?_cons_zero, Option.getD_some] using ha
      have hTime : (LCFSTermination.next sample).1.1.2.1 = sample.1.1.2.1 + (r : ℝ) := by
        simp only [LCFSTermination.next, hd, hNot, ↓reduceIte, eventMap,
          Bool.false_eq_true, completeStep, Queue.complete, Queue.threshold, hs,
          LCFSClockRestart.serviceThreshold, List.getElem?_cons_zero, Option.getD_some]
      have hNewStack : (LCFSTermination.next sample).1.1.1 = stack := by
        simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap,
          Bool.false_eq_true, completeStep, Queue.complete, hs, List.drop_succ_cons, List.drop_zero]
      constructor
      · rw [hParsed', hTime, hNewStack]
        exact hw.2
      · rw [hParsed']
        intro p hMem
        exact h.noClear p (by rw [hp]; exact List.mem_cons_of_mem _ hMem)
      · rw [hParsed']
        intro p hMem
        rcases List.mem_cons.mp hMem with hMem | hMem
        · subst p
          have hId : packet.1 < (ofHistory sample.1.1).1 := by
            apply identity_lt sample.1.1.2.2
            change packet.1 ∈ (ofHistory sample.1.1).2.1.map Prod.fst ++ _
            rw [hp]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨packet, List.mem_cons_self .., rfl⟩)
          have hNoClear := h.noClear packet (by rw [hp]; exact List.mem_cons_self ..)
          have hHead := hw.1
          rw [hArrival packet (List.mem_cons_self ..)] at hHead
          have hFinish : arrival (packet.1 : ℤ) + ((ofHistory sample.1.1).1 : ℝ) - packet.1 ≤
              arrival ((ofHistory sample.1.1).1 : ℤ) := by
            have hBound : (r : ℝ) ≤ sample.2 := by
              have hNot := le_of_not_gt ha
              simpa only [Queue.threshold, hs, LCFSClockRestart.serviceThreshold,
                List.getElem?_cons_zero, Option.getD_some] using hNot
            linarith
          rw [departure_eq_of_boundary arrival packet.1 _ hId hNoClear hFinish]
          linarith
        · exact h.completed p hMem

theorem source_gap_nonneg (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    0 ≤ ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).2 := by
  have hGood := LCFSTermination.good_iterate (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ)
    (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0)
    (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _)
    (fun k => NNReal.coe_nonneg _) (LCFSTermination.source_clearing_bound gaps hExists) n
  have hProjection : (LCFSTermination.trackedNext^[n]
      (LCFSTermination.initial (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ))).1 =
      (LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps) :=
    LCFSTermination.tracked_iterate_fst _ n
  rw [← hProjection]
  exact hGood.gap_nonneg

theorem source_invariant (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    Invariant (BilateralRenewal.anchor gaps)
      ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  induction n with
  | zero => exact invariant_initial _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact invariant_next _ _ ih (source_faithful_arrivals gaps hExists n)
      (source_next_arrival_epoch gaps hExists n) (source_gap_nonneg gaps hExists n)

/-- Full packet-lifetime agreement, including arrival-index identities:
the actual stopped history contains exactly the first-clearing lifetime
of every arrival in its busy period. Completion order may differ from
arrival order, hence the permutation. -/
theorem returned_source_lifetimes (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    let parsed := ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1
    parsed.2.2.Perm ((List.range parsed.1).map (fun id =>
      (id, BilateralRenewal.anchor gaps (id : ℤ),
        LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) (id : ℤ)))) := by
  let parsed := ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1
  let canonical : ℕ → Packet := fun id => (id, BilateralRenewal.anchor gaps (id : ℤ),
    LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) (id : ℤ))
  have hIds := returned_source_all_packets gaps hExists
  have hArrivals := (source_faithful_arrivals gaps hExists
    (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))).2
  have hDepartures := (source_invariant gaps hExists
    (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))).completed
  have hRecords : parsed.2.2 = (parsed.2.2.map Prod.fst).map canonical := by
    rw [List.map_map]
    symm
    calc
      _ = parsed.2.2.map id := by
        apply List.map_congr_left
        intro packet hp
        change (packet.1, BilateralRenewal.anchor gaps (packet.1 : ℤ),
          LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) (packet.1 : ℤ)) = packet
        apply Prod.ext
        · rfl
        exact Prod.ext (hArrivals packet hp).symm (hDepartures packet hp).symm
      _ = _ := List.map_id _
  change parsed.2.2.Perm ((List.range parsed.1).map canonical)
  rw [hRecords]
  exact hIds.map canonical

theorem returned_count_eq_busyCount (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    (ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).1 =
      LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0 := by
  let n := LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps)
  let state := (LCFSTermination.trackedNext^[n])
    (LCFSTermination.initial (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ))
  have hProjection : state.1 = LCFSTermination.returned (LCFSTermination.sourceSample gaps) :=
    LCFSTermination.tracked_iterate_fst _ n
  have hGood := LCFSTermination.good_iterate (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ)
    (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0)
    (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _)
    (fun k => NNReal.coe_nonneg _) (LCFSTermination.source_clearing_bound gaps hExists) n
  have hWork := hGood.work
  change (state.1.1.1.1.sum : ℝ) + state.1.1.1.2.1 = 1 + (state.2 : ℝ) at hWork
  have hCount := count_tracked_iterate (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ) n
  change (ofHistory state.1.1.1).1 = state.2 + 1 at hCount
  have hNil : state.1.1.1.1 = [] := by
    apply List.length_eq_zero_iff.mp
    rw [hProjection]
    obtain ⟨k, hk, _⟩ := LCFSTermination.source_busy_terminates gaps hExists
    exact (LCFSTermination.returnIndex_spec ⟨k, hk⟩).1
  rw [hNil, List.sum_nil, NNReal.coe_zero, zero_add] at hWork
  have hTime := LCFSTermination.returned_source_time gaps hExists
  simp only [LCFSSourcePaths.departure, BilateralRenewal.anchor_zero, zero_add] at hTime
  rw [← hProjection] at hTime ⊢
  rw [hCount]
  have hReal : ((state.2 + 1 : ℕ) : ℝ) = LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  exact_mod_cast hReal

def marked (history : Queue.History) : Measure (ℝ × ℝ) :=
  FiniteCounting.counting ((ofHistory history).2.2.map Prod.snd)

theorem measurable_marked : Measurable marked :=
  FiniteCounting.measurable_counting.comp
    (FiniteListSpace.measurable_map _ measurable_ofHistory.snd.snd _ measurable_snd.snd)

def sourceMarked (gaps : BilateralRenewal.Gaps) : Measure (ℝ × ℝ) :=
  FiniteCounting.counting ((List.range (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0)).map
    (fun id : ℕ => (BilateralRenewal.anchor gaps (id : ℤ),
      LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) (id : ℤ))))

/-- The complete marked packet measure of the stopped event explorer
equals the finite source-driven busy-block measure. All packet arrival
and departure marks are identified jointly. -/
theorem returned_marked_eq_source (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    marked (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1 = sourceMarked gaps := by
  have hPerm := (returned_source_lifetimes gaps hExists).map Prod.snd
  rw [returned_count_eq_busyCount gaps hExists] at hPerm
  simp only [List.map_map, Function.comp_def] at hPerm
  exact LCFSChildRelabel.counting_perm hPerm

def packetLaw (rate : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  (LCFSTermination.returnedLaw rate).map (fun sample => marked sample.1.1)

theorem packetLaw_probability {rate : ℝ} (hr : 0 < rate) :
    IsProbabilityMeasure (packetLaw rate) := by
  have := LCFSTermination.returnedLaw_probability hr
  unfold packetLaw
  infer_instance

theorem packetLaw_from_source {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    packetLaw (rate : ℝ) = (EquilibriumExponential.gapProcessLaw rate).map sourceMarked := by
  unfold packetLaw
  have hMarked : Measurable (fun sample : LCFSTermination.Raw => marked sample.1.1) :=
    measurable_marked.comp measurable_fst.fst
  rw [← LCFSTermination.returnedLaw_from_source hr,
    Measure.map_map hMarked
      (LCFSTermination.measurable_returned.comp (LCFSTermination.sourceSample_preserving hr).measurable)]
  apply Measure.map_congr
  filter_upwards [LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hg
  exact returned_marked_eq_source gaps (hg 0)

/-- Regeneration for the full actual busy-period packet measure: the
unused iid tail and residual exponential gap are jointly independent of
all observed packet lifetimes. -/
theorem packet_restart_joint_law {rate : ℝ} (hr : 0 < rate) (hRate : rate < 1) :
    (LCFSTermination.returnedLaw rate).map
      (fun sample : LCFSTermination.Raw => ((marked sample.1.1, sample.1.2), sample.2)) =
      ((packetLaw rate).prod (tailLaw rate)).prod (expMeasure rate) := by
  let μ := stoppedHistoryLaw rate Queue.threshold Queue.complete Queue.arrive Queue.terminal
    (Measure.dirac Queue.initial)
  have : IsProbabilityMeasure μ := LCFSStoppedLaw.stoppedHistoryLaw_probability hr hRate
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  have hMarked : Measurable (fun sample : LCFSTermination.Raw => marked sample.1.1) :=
    measurable_marked.comp measurable_fst.fst
  have hPacket : packetLaw rate = μ.map marked := by
    unfold packetLaw
    unfold μ
    rw [← LCFSStoppedLaw.returned_history_marginal hr hRate]
    have hProjection : Measurable (fun sample : LCFSTermination.Raw => sample.1.1) :=
      measurable_fst.fst
    exact (Measure.map_map measurable_marked hProjection).symm
  have hp : MeasurePreserving marked μ (μ.map marked) := ⟨measurable_marked, rfl⟩
  have hProduct := (hp.prod (MeasurePreserving.id (tailLaw rate))).prod
    (MeasurePreserving.id (expMeasure rate))
  rw [LCFSStoppedLaw.returned_joint_law hr hRate, hPacket]
  exact hProduct.map_eq

end ButterflyQueues.LCFSPacketLifetime
