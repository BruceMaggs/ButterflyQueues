module
public import ButterflyQueues.LCFSProtectedStack

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSPacketParser
open LCFSEventIteration

/-- An arrival-index identity and its recorded arrival epoch. -/
abbrev Pending := ℕ × ℝ
/-- Identity, arrival epoch, and completion epoch. -/
abbrev Packet := ℕ × (ℝ × ℝ)
abbrev State := ℕ × (List Pending × List Packet)
abbrev Event := ℝ × Bool

def empty : State := (0, [], [])

/-- An arrival allocates the next unused identity; a completion removes
the most recently arrived unfinished packet. Malformed empty completions
are ignored, a case excluded for actual queue histories below. -/
def consume (event : Event) (state : State) : State :=
  if event.2 then (state.1 + 1, (state.1, event.1) :: state.2.1, state.2.2)
  else if state.2.1.length = 0 then state
  else (state.1, state.2.1.drop 1,
    ((state.2.1[0]?.getD (0, 0)).1,
      (state.2.1[0]?.getD (0, 0)).2, event.1) :: state.2.2)

/-- Queue event lists are stored in reverse chronological order. -/
def parse : List Event → State
  | [] => empty
  | event :: events => consume event (parse events)

theorem consume_arrival (time : ℝ) (state : State) :
    consume (time, true) state =
      (state.1 + 1, (state.1, time) :: state.2.1, state.2.2) := rfl

theorem consume_completion (time : ℝ) (n : ℕ) (packet : Pending)
    (pending : List Pending) (completed : List Packet) :
    consume (time, false) (n, packet :: pending, completed) =
      (n, pending, (packet.1, packet.2, time) :: completed) := by
  simp [consume]

def identities (state : State) : List ℕ :=
  state.2.1.map Prod.fst ++ state.2.2.map Prod.fst

/-- Every allocated identity occurs exactly once, either pending or
completed. In particular a completion can neither duplicate nor lose it. -/
def Allocated (state : State) : Prop := (identities state).Perm (List.range state.1)

theorem allocated_consume (event : Event) (state : State) (h : Allocated state) :
    Allocated (consume event state) := by
  rcases event with ⟨time, arrival⟩
  rcases state with ⟨n, pending, completed⟩
  cases arrival with
  | true =>
    change (n :: (pending.map Prod.fst ++ completed.map Prod.fst)).Perm (List.range (n + 1))
    rw [List.range_succ]
    exact (List.Perm.cons n h).trans (show (n :: List.range n).Perm (List.range n ++ [n]) from
      List.perm_append_comm (l₁ := [n]) (l₂ := List.range n))
  | false =>
    cases pending with
    | nil => exact h
    | cons packet rest =>
      rw [consume_completion]
      change (rest.map Prod.fst ++ packet.1 :: completed.map Prod.fst).Perm (List.range n)
      exact (List.perm_middle).trans h

theorem allocated_parse (events : List Event) : Allocated (parse events) := by
  induction events with
  | nil => exact List.Perm.refl []
  | cons event events ih => exact allocated_consume event (parse events) ih

theorem identities_nodup (events : List Event) : (identities (parse events)).Nodup :=
  (allocated_parse events).nodup_iff.mpr List.nodup_range

theorem identity_lt (events : List Event) (id : ℕ)
    (h : id ∈ identities (parse events)) : id < (parse events).1 :=
  List.mem_range.mp ((allocated_parse events).mem_iff.mp h)

theorem measurable_consume : Measurable (fun pair : Event × State => consume pair.1 pair.2) := by
  have hId : Measurable (fun pair : Event × State => pair.2.1) := measurable_snd.fst
  have hPending : Measurable (fun pair : Event × State => pair.2.2.1) := measurable_snd.snd.fst
  have hCompleted : Measurable (fun pair : Event × State => pair.2.2.2) := measurable_snd.snd.snd
  have hHead := (FiniteListSpace.measurable_getD 0).comp hPending
  exact Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_const)
    ((hId.add measurable_const).prodMk
      ((FiniteListSpace.measurable_cons.comp ((hId.prodMk measurable_fst.fst).prodMk hPending)).prodMk hCompleted))
    (Measurable.ite (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp hPending) measurable_const)
      measurable_snd (hId.prodMk (((FiniteListSpace.measurable_drop 1).comp hPending).prodMk
        (FiniteListSpace.measurable_cons.comp
          ((hHead.fst.prodMk (hHead.snd.prodMk measurable_fst.fst)).prodMk hCompleted)))))

def parseSteps : ℕ → List Event → State
  | 0, _ => empty
  | n + 1, events => if events.length = 0 then empty
      else consume (events[0]?.getD (0, false)) (parseSteps n (events.drop 1))

theorem parseSteps_eq (n : ℕ) (events : List Event) (hn : events.length ≤ n) :
    parseSteps n events = parse events := by
  induction n generalizing events with
  | zero => have he : events = [] := List.length_eq_zero_iff.mp (by omega); subst events; rfl
  | succ n ih =>
    cases events with
    | nil => rfl
    | cons event events =>
      simp only [parseSteps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
        List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero, parse]
      rw [ih events (by simpa using Nat.le_of_succ_le_succ hn)]

theorem measurable_parseSteps (n : ℕ) : Measurable (parseSteps n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite (measurableSet_eq_fun FiniteListSpace.measurable_length measurable_const)
      measurable_const (measurable_consume.comp ((FiniteListSpace.measurable_getD 0).prodMk
        (ih.comp (FiniteListSpace.measurable_drop 1))))

theorem measurable_parse : Measurable parse := by
  have h := FiniteListSpace.measurable_eval
    (fun events : List Event => fun n => parseSteps n events) measurable_parseSteps
    List.length FiniteListSpace.measurable_length
  convert h using 1
  funext events
  exact (parseSteps_eq _ events le_rfl).symm

def ofHistory (history : Queue.History) : State := parse history.2.2

theorem measurable_ofHistory : Measurable ofHistory :=
  measurable_parse.comp measurable_snd.snd

def Consistent (sample : LCFSTermination.Raw) : Prop :=
  (ofHistory sample.1.1).2.1.length = sample.1.1.1.length

theorem next_arrival (sample : LCFSTermination.Raw)
    (hDone : ¬ LCFSTermination.done sample)
    (hArrival : sample.2 < Queue.threshold sample.1.1) :
    ofHistory (LCFSTermination.next sample).1.1 =
      consume (sample.1.1.2.1 + sample.2, true) (ofHistory sample.1.1) := by
  simp only [LCFSTermination.next, hDone, hArrival, ↓reduceIte,
    eventMap, arrivalStep, swapLast, Function.comp_apply, Queue.arrive, ofHistory, parse]

theorem next_completion (sample : LCFSTermination.Raw)
    (hDone : ¬ LCFSTermination.done sample)
    (hArrival : ¬ sample.2 < Queue.threshold sample.1.1) :
    ofHistory (LCFSTermination.next sample).1.1 =
      consume (sample.1.1.2.1 + Queue.threshold sample.1.1, false) (ofHistory sample.1.1) := by
  simp only [LCFSTermination.next, hDone, hArrival, ↓reduceIte,
    eventMap, Bool.false_eq_true, completeStep, Queue.complete, ofHistory, parse]

theorem consistent_next (sample : LCFSTermination.Raw) (h : Consistent sample)
    (hGap : 0 ≤ sample.2) : Consistent (LCFSTermination.next sample) := by
  classical
  by_cases hd : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, hd, ↓reduceIte] using h
  · by_cases ha : sample.2 < Queue.threshold sample.1.1
    · have hLen := LCFSTermination.arrival_length sample.1.1.1 sample.2 hGap ha
      change (ofHistory (LCFSTermination.next sample).1.1).2.1.length = _
      rw [next_arrival sample hd ha, consume_arrival]
      simp only [List.length_cons]
      rw [h]
      simpa only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap,
        arrivalStep, swapLast, Function.comp_apply, Queue.arrive] using hLen.symm
    · have hp : (ofHistory sample.1.1).2.1.length ≠ 0 := by
        rw [h]
        exact hd
      change (ofHistory (LCFSTermination.next sample).1.1).2.1.length = _
      rw [next_completion sample hd ha]
      simp only [consume, Bool.false_eq_true, hp, ↓reduceIte, List.length_drop]
      rw [h]
      simp only [LCFSTermination.next, hd, ha, ↓reduceIte, eventMap,
        Bool.false_eq_true, completeStep, Queue.complete, List.length_drop]

theorem consistent_initial (future : Tail) (gap : ℝ) :
    Consistent ((Queue.initial, future), gap) := rfl

theorem source_consistent (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    Consistent ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply consistent_next _ ih
    have hGood := LCFSTermination.good_iterate (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ)
      (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0)
      (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _)
      (fun k => NNReal.coe_nonneg _) (LCFSTermination.source_clearing_bound gaps hExists) n
    have hProjection := LCFSTermination.tracked_iterate_fst
      (LCFSTermination.initial (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ)) n
    change (LCFSTermination.trackedNext^[n]
      (LCFSTermination.initial (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ))).1 =
      (LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps) at hProjection
    rw [← hProjection]
    exact hGood.gap_nonneg

theorem returned_source_pending_empty (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    (ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1 = [] := by
  apply List.length_eq_zero_iff.mp
  rw [show (ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1.length =
      (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.1.length from
    source_consistent gaps hExists _]
  obtain ⟨n, hn, _⟩ := LCFSTermination.source_busy_terminates gaps hExists
  exact (LCFSTermination.returnIndex_spec ⟨n, hn⟩).1

/-- Every arrival in a completed concrete source history has exactly one
completed lifetime record, and there are no pending identities. -/
theorem returned_source_all_packets (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    let parsed := ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1
    (parsed.2.2.map Prod.fst).Perm (List.range parsed.1) := by
  have h := allocated_parse (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.2.2
  change ((ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.1.map Prod.fst ++
    (ofHistory (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1).2.2.map Prod.fst).Perm _ at h
  rw [returned_source_pending_empty gaps hExists] at h
  exact h

/-- Arrival epochs are retained together with their arrival-index identity. -/
def FaithfulArrivals (arrival : ℕ → ℝ) (state : State) : Prop :=
  (∀ packet ∈ state.2.1, packet.2 = arrival packet.1) ∧
  (∀ packet ∈ state.2.2, packet.2.1 = arrival packet.1)

theorem faithful_consume (arrival : ℕ → ℝ) (event : Event) (state : State)
    (h : FaithfulArrivals arrival state) (hNew : event.2 = true → event.1 = arrival state.1) :
    FaithfulArrivals arrival (consume event state) := by
  rcases state with ⟨n, pending, completed⟩
  rcases event with ⟨time, kind⟩
  cases kind with
  | true =>
    change (∀ p ∈ (n, time) :: pending, p.2 = arrival p.1) ∧ _
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p; exact hNew rfl
      · exact h.1 p hp
    · exact h.2
  | false =>
    cases pending with
    | nil => exact h
    | cons p pending =>
      rw [consume_completion]
      constructor
      · intro q hq; exact h.1 q (List.mem_cons_of_mem _ hq)
      · intro q hq
        rcases List.mem_cons.mp hq with hq | hq
        · subst q; exact h.1 p (List.mem_cons_self ..)
        · exact h.2 q hq

theorem count_trackedNext (state : LCFSTermination.Tracked)
    (h : (ofHistory state.1.1.1).1 = state.2 + 1) :
    (ofHistory (LCFSTermination.trackedNext state).1.1.1).1 =
      (LCFSTermination.trackedNext state).2 + 1 := by
  classical
  by_cases hd : LCFSTermination.done state.1
  · simpa only [LCFSTermination.trackedNext, hd, ↓reduceIte] using h
  · by_cases ha : state.1.2 < Queue.threshold state.1.1.1
    · simp only [LCFSTermination.trackedNext, hd, ha, ↓reduceIte]
      rw [next_arrival state.1 hd ha, consume_arrival, h]
    · simp only [LCFSTermination.trackedNext, hd, ha, ↓reduceIte]
      rw [next_completion state.1 hd ha]
      simp only [consume, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> exact h

theorem count_tracked_iterate (future : Tail) (gap : ℝ) (n : ℕ) :
    (ofHistory ((LCFSTermination.trackedNext^[n])
      (LCFSTermination.initial future gap)).1.1.1).1 =
      ((LCFSTermination.trackedNext^[n]) (LCFSTermination.initial future gap)).2 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact count_trackedNext _ ih

theorem source_next_arrival_epoch (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    let sample := (LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)
    sample.1.1.2.1 + sample.2 =
      BilateralRenewal.anchor gaps ((ofHistory sample.1.1).1 : ℤ) := by
  let tracked := (LCFSTermination.trackedNext^[n])
    (LCFSTermination.initial (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ))
  have hProjection : tracked.1 = (LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps) :=
    LCFSTermination.tracked_iterate_fst _ n
  have hGood := LCFSTermination.good_iterate (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ)
    (LCFSSourcePaths.busyCount (BilateralRenewal.anchor gaps) 0)
    (LCFSSourcePaths.busyCount_positive _ _) (NNReal.coe_nonneg _)
    (fun k => NNReal.coe_nonneg _) (LCFSTermination.source_clearing_bound gaps hExists) n
  have hCount := count_tracked_iterate (LCFSTermination.sourceTail gaps) (gaps 0 : ℝ) n
  change (ofHistory tracked.1.1.1).1 = tracked.2 + 1 at hCount
  have hDeadline := hGood.deadline
  change tracked.1.1.1.2.1 + tracked.1.2 = _ at hDeadline
  dsimp only
  rw [← hProjection, hCount, LCFSTermination.source_epoch]
  exact hDeadline

theorem source_faithful_arrivals (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    FaithfulArrivals (fun id => BilateralRenewal.anchor gaps (id : ℤ))
      (ofHistory ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1) := by
  induction n with
  | zero => simp [ofHistory, LCFSTermination.sourceSample, Queue.initial, parse, consume,
      empty, FaithfulArrivals, BilateralRenewal.anchor_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let sample := (LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)
    change FaithfulArrivals _ (ofHistory (LCFSTermination.next sample).1.1)
    by_cases hd : LCFSTermination.done sample
    · simpa only [LCFSTermination.next, hd, ↓reduceIte] using ih
    · by_cases ha : sample.2 < Queue.threshold sample.1.1
      · rw [next_arrival sample hd ha]
        exact faithful_consume _ _ _ ih (fun _ => source_next_arrival_epoch gaps hExists n)
      · rw [next_completion sample hd ha]
        exact faithful_consume _ _ _ ih (by simp)

end ButterflyQueues.LCFSPacketParser
