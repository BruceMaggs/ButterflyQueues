module
public import ButterflyQueues.PSTraceLocation
public import ButterflyQueues.LCFSWindowRecords
public import ButterflyQueues.PSWordComposition
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSTimedRecords
open LCFSStackReversal (Action elapsed)
open LCFSTimedReversal (Event observe)

def selected (arrival : Bool) (events : List Event) : List ℝ :=
  if arrival then LCFSArrivalReplay.observedArrivals events else LCFSFiniteReconstruction.observedDepartures events

theorem selected_append (arrival : Bool) (xs ys : List Event) :
    selected arrival (xs ++ ys) = selected arrival xs ++ selected arrival ys := by
  cases arrival <;> simp [selected, LCFSArrivalReplay.observedArrivals, LCFSFiniteReconstruction.observedDepartures]

theorem selected_mem {arrival : Bool} {events : List Event} {t : ℝ} (ht : t ∈ selected arrival events) :
    ∃ e ∈ events, e.1 = t := by
  cases arrival with
  | false => exact LCFSContinuingRecords.observed_departure_mem ht
  | true =>
      obtain ⟨⟨s, kind⟩, hs, he⟩ := List.mem_filterMap.mp ht
      cases kind with
      | false => cases he
      | true => exact ⟨(s, true), hs, Option.some.inj he⟩

theorem selected_bounds (arrival : Bool) (clock : ℝ) (actions : List Action) {t : ℝ}
    (ht : t ∈ selected arrival (observe clock actions)) : clock ≤ t ∧ t ≤ clock + elapsed actions := by
  obtain ⟨e, he, rfl⟩ := selected_mem ht
  exact LCFSContinuingRecords.observe_bounds clock actions he

theorem list_window {events before middle after : List ℝ} {L R : ℝ}
    (he : events = before ++ middle ++ after)
    (hBefore : ∀ t ∈ before, t ≤ L) (hMiddle : ∀ t ∈ middle, L ≤ t ∧ t ≤ R)
    (hAfter : ∀ t ∈ after, R ≤ t) (hNoL : L ∉ events) (hNoR : R ∉ events) :
    (FiniteCounting.counting events).restrict (Ioc L R) = FiniteCounting.counting middle := by
  have hMidStrict : ∀ t ∈ middle, L < t ∧ t ≤ R := by
    intro t ht
    refine ⟨lt_of_le_of_ne (hMiddle t ht).1 ?_, (hMiddle t ht).2⟩
    intro hEq
    apply hNoL
    rw [he, hEq]
    exact List.mem_append_left _ (List.mem_append_right _ ht)
  have hAfterStrict : ∀ t ∈ after, R < t := by
    intro t ht
    apply lt_of_le_of_ne (hAfter t ht)
    intro hEq
    apply hNoR
    rw [he, hEq]
    exact List.mem_append_right _ ht
  rw [he, PSVirtualTraceClock.counting_append, PSVirtualTraceClock.counting_append,
    Measure.restrict_add, Measure.restrict_add,
    LCFSWindowRecords.counting_restrict_zero before measurableSet_Ioc (by
      intro t ht hs
      exact (not_lt_of_ge (hBefore t ht)) hs.1),
    LCFSWindowRecords.counting_restrict_self middle measurableSet_Ioc hMidStrict,
    LCFSWindowRecords.counting_restrict_zero after measurableSet_Ioc (by
      intro t ht hs
      exact (not_lt_of_ge hs.2) (hAfterStrict t ht)), zero_add, add_zero]
theorem selected_shift (arrival : Bool) (events : List Event) (h : ℝ) :
    selected arrival (events.map (LCFSTimedReversal.shift h)) = (selected arrival events).map (fun t => t + h) := by
  cases arrival <;> induction events with
  | nil => rfl
  | cons e rest ih =>
      obtain ⟨t, kind⟩ := e
      cases kind <;> simp_all [selected, LCFSArrivalReplay.observedArrivals,
        LCFSFiniteReconstruction.observedDepartures, LCFSTimedReversal.shift]

theorem selected_observe_shift (arrival : Bool) (clock h : ℝ) (actions : List Action) :
    selected arrival (observe (clock + h) actions) =
      (selected arrival (observe clock actions)).map (fun t => t + h) := by
  rw [LCFSTimedReversal.observe_shift, selected_shift]

def recordMeasure (arrival : Bool) (clock : ℝ) (actions : List Action) : Measure ℝ :=
  FiniteCounting.counting (selected arrival (observe clock actions))

theorem recordMeasure_shift (arrival : Bool) (clock h : ℝ) (actions : List Action) :
    recordMeasure arrival (clock + h) actions = (recordMeasure arrival clock actions).map (fun t => t + h) := by
  unfold recordMeasure
  rw [selected_observe_shift, FiniteCounting.counting_map _ _ (by fun_prop)]

theorem departure_times (clock : NNReal) (actions : List Action) :
    LCFSFiniteReconstruction.observedDepartures (observe (clock : ℝ) actions) =
      (PSVirtualDepartureTrace.departureTimes clock actions).map (fun t : NNReal => (t : ℝ)) := by
  induction actions generalizing clock with
  | nil => rfl
  | cons a rest ih =>
      simp only [LCFSFiniteReconstruction.observedDepartures] at ih
      cases a <;> simp [observe, LCFSTimedReversal.emissions, LCFSStackReversal.Action.duration,
        LCFSFiniteReconstruction.observedDepartures, PSVirtualDepartureTrace.departureTimes,
        ← NNReal.coe_add, ih]
theorem trace_window (arrival : Bool) (clock : ℝ) (full before rest middle after : List Action)
    (L M : NNReal)
    (hFirst : ∀ c : ℝ, observe c full = observe c before ++ observe (c + (L : ℝ)) rest)
    (hSecond : ∀ c : ℝ, observe c rest = observe c middle ++ observe (c + (M : ℝ)) after)
    (hBefore : elapsed before = L) (hMiddle : elapsed middle = M)
    (hNoL : clock + (L : ℝ) ∉ selected arrival (observe clock full))
    (hNoR : clock + (L : ℝ) + M ∉ selected arrival (observe clock full)) :
    (recordMeasure arrival clock full).restrict (Ioc (clock + (L : ℝ)) (clock + (L : ℝ) + M)) =
      recordMeasure arrival (clock + L) middle := by
  apply list_window (before := selected arrival (observe clock before))
    (middle := selected arrival (observe (clock + L) middle))
    (after := selected arrival (observe (clock + L + M) after))
  · rw [hFirst clock, hSecond (clock + L), selected_append, selected_append]
    exact (List.append_assoc _ _ _).symm
  · intro t ht
    have h := (selected_bounds arrival clock before ht).2
    rwa [hBefore] at h
  · intro t ht
    have h := selected_bounds arrival (clock + L) middle ht
    rwa [hMiddle] at h
  · intro t ht
    exact (selected_bounds arrival (clock + L + M) after ht).1
  · exact hNoL
  · exact hNoR
theorem recordMeasure_nn (arrival : Bool) (clock : NNReal) (actions : List Action) :
    recordMeasure arrival (clock : ℝ) actions = if arrival then
      PSWordComposition.realCount (LCFSArrivalReplay.times clock actions) else
      PSWordComposition.realCount (PSVirtualDepartureTrace.departureTimes clock actions) := by
  cases arrival
  · change FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures (observe (clock : ℝ) actions)) = _
    rw [departure_times]
    rfl
  · change FiniteCounting.counting (LCFSArrivalReplay.observedArrivals (observe (clock : ℝ) actions)) = _
    rw [LCFSArrivalReplay.observed_times]
    rfl
theorem singleton_zero_iff (xs : List ℝ) (x : ℝ) : FiniteCounting.counting xs {x} = 0 ↔ x ∉ xs := by
  classical
  rw [FiniteCountingUniqueness.singleton_count]
  simp [List.count_eq_zero]

theorem event_boundary (clock : ℝ) (actions : List Action) {e : Event}
    (he : e ∈ observe clock actions) :
    ∃ t ∈ PSTraceLocation.boundaries actions, e.1 = clock + (t : ℝ) := by
  induction actions generalizing clock with
  | nil => simp [observe] at he
  | cons a rest ih =>
      rcases List.mem_append.mp he with hh | ht
      · refine ⟨0, PSTraceLocation.zero_mem _, ?_⟩
        have hc : e.1 = clock := by
          cases a with
          | service h => cases hh
          | arrival => exact congrArg Prod.fst (List.mem_singleton.mp hh)
          | departure => exact congrArg Prod.fst (List.mem_singleton.mp hh)
        simpa using hc
      · obtain ⟨t, ht, he⟩ := ih (clock + a.duration) ht
        refine ⟨a.duration + t, PSTraceLocation.shifted_mem a rest ht, ?_⟩
        rw [he, NNReal.coe_add]
        ring

theorem no_selected_at_cut (arrival : Bool) (clock : ℝ) (actions : List Action) (t : NNReal)
    (hn : t ∉ PSTraceLocation.boundaries actions) :
    clock + (t : ℝ) ∉ selected arrival (observe clock actions) := by
  intro ht
  obtain ⟨e, he, hEq⟩ := selected_mem ht
  obtain ⟨s, hs, hTime⟩ := event_boundary clock actions he
  have hst : s = t := by
    apply NNReal.eq
    linarith
  subst s
  exact hn hs
end ButterflyQueues.PSTimedRecords