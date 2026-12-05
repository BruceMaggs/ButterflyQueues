module
public import ButterflyQueues.LCFSObservationRestart
public import ButterflyQueues.LCFSTraceAssembly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSWindowRecords
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSEventIteration
  LCFSChronologicalTrace LCFSContinuingExplorer LCFSContinuingClock LCFSObservationCut
  LCFSObservationRestart LCFSFiniteReconstruction

theorem next_events (sample : LCFSTermination.Raw) :
    ∃ kind : Bool, (next sample).1.1.2.2 =
      ((next sample).1.1.2.1, kind) :: sample.1.1.2.2 := by
  classical
  by_cases ha : arrives sample
  · rw [next_arrival ha]; exact ⟨true, rfl⟩
  · rw [next_completion ha]; exact ⟨false, rfl⟩

theorem cut_to_next_strict (sample : LCFSTermination.Raw) (hReg : RegularRaw sample)
    (T : ℝ) (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1) :
    ∃ actions : List Action, Realizes (history sample T) actions (next sample).1.1 ∧
      ∀ event ∈ LCFSTimedReversal.observe T actions, T < event.1 := by
  obtain ⟨actions, hActions⟩ := cut_to_next sample hReg T hBefore hAfter
  refine ⟨actions, hActions, ?_⟩
  obtain ⟨kind, hNext⟩ := next_events sample
  have he := hActions.events_eq
  change (next sample).1.1.2.2 =
    (LCFSTimedReversal.observe T actions).reverse ++ sample.1.1.2.2 at he
  rw [hNext] at he
  have hCancel : [((next sample).1.1.2.1, kind)] = (LCFSTimedReversal.observe T actions).reverse :=
    List.append_cancel_right he
  intro event hEvent
  have hm : event ∈ [((next sample).1.1.2.1, kind)] := by
    rw [hCancel, List.mem_reverse]; exact hEvent
  have hEq := List.mem_singleton.mp hm
  simpa only [hEq] using hAfter

theorem cut_to_later_cut_strict (sample : LCFSTermination.Raw) (hReg : RegularRaw sample)
    (T : ℝ) (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1)
    (k : ℕ) (S : ℝ)
    (hEndBefore : ((next^[k + 1]) sample).1.1.2.1 ≤ S)
    (hEndAfter : S < (next ((next^[k + 1]) sample)).1.1.2.1) :
    ∃ actions : List Action,
      Realizes (history sample T) actions (history ((next^[k + 1]) sample) S) ∧
      ∀ event ∈ LCFSTimedReversal.observe T actions, T < event.1 := by
  obtain ⟨first, hFirst, hStrict⟩ := cut_to_next_strict sample hReg T hBefore hAfter
  obtain ⟨middle, hMiddle⟩ := LCFSContinuingExplorer.iterate_realizes (next sample) (regular_next hReg) k
  rw [← Function.iterate_succ_apply] at hMiddle
  let last : List Action := [.service (Real.toNNReal (S - ((next^[k + 1]) sample).1.1.2.1))]
  have hLast : Realizes ((next^[k + 1]) sample).1.1 last (history ((next^[k + 1]) sample) S) :=
    partial_realizes _ (regular_iterate hReg (k + 1)) S hEndBefore hEndAfter
  refine ⟨(first ++ middle) ++ last, (hFirst.append hMiddle).append hLast, ?_⟩
  intro event hEvent
  rw [LCFSTimedReversal.observe_append] at hEvent
  have hNoLast : LCFSTimedReversal.observe (T + (elapsed (first ++ middle) : ℝ)) last = [] := by
    simp [last, LCFSTimedReversal.observe, LCFSTimedReversal.emissions]
  rw [hNoLast, List.append_nil, LCFSTimedReversal.observe_append] at hEvent
  rcases List.mem_append.mp hEvent with hf | hm
  · exact hStrict event hf
  · have hc := hFirst.clock_eq
    change (next sample).1.1.2.1 = T + (elapsed first : ℝ) at hc
    rw [← hc] at hm
    exact hAfter.trans_le (LCFSContinuingRecords.observe_bounds _ middle hm).1

theorem counting_restrict_self (events : List ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ t ∈ events, t ∈ s) :
    (FiniteCounting.counting events).restrict s = FiniteCounting.counting events := by
  classical
  induction events with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons t rest ih =>
    rw [LCFSChildRelabel.counting_cons, Measure.restrict_add, restrict_dirac' hs,
      ite_eq_left (h t (by simp)), ih (fun u hu => h u (by simp [hu]))]

theorem counting_restrict_zero (events : List ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ t ∈ events, t ∉ s) : (FiniteCounting.counting events).restrict s = 0 := by
  classical
  induction events with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons t rest ih =>
    rw [LCFSChildRelabel.counting_cons, Measure.restrict_add, restrict_dirac' hs,
      ite_eq_right (h t (by simp)), ih (fun u hu => h u (by simp [hu])), zero_add]

/-- Restricting the complete record history to a later window removes
exactly the old history and retains every new departure, with multiplicity. -/
theorem trace_window {before after : Queue.History} {actions : List Action}
    (hTrace : Realizes before actions after)
    (hOld : ∀ event ∈ before.2.2, event.1 ≤ before.2.1)
    (hStrict : ∀ event ∈ LCFSTimedReversal.observe before.2.1 actions, before.2.1 < event.1) :
    (FiniteCounting.counting (observedDepartures after.2.2)).restrict (Ioc before.2.1 after.2.1) =
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe before.2.1 actions)) := by
  rw [hTrace.events_eq]
  simp only [observedDepartures, List.filterMap_append]
  rw [LCFSTraceAssembly.counting_append, Measure.restrict_add]
  change (FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe before.2.1 actions).reverse)).restrict _ +
    (FiniteCounting.counting (observedDepartures before.2.2)).restrict _ = _
  rw [LCFSChronologicalDepartures.observed_reverse]
  rw [counting_restrict_self _ measurableSet_Ioc (by
    intro t ht
    obtain ⟨event, he, hEq⟩ := LCFSContinuingRecords.observed_departure_mem ht
    rw [← hEq]
    exact ⟨hStrict event he, by
      have hu := (LCFSContinuingRecords.observe_bounds before.2.1 actions he).2
      rwa [← hTrace.clock_eq] at hu⟩)]
  rw [counting_restrict_zero _ measurableSet_Ioc (by
    intro t ht hm
    obtain ⟨event, he, hEq⟩ := LCFSContinuingRecords.observed_departure_mem ht
    exact (not_lt_of_ge (hOld event he)) (hEq.symm ▸ hm.1)), add_zero]
  rfl

/-- The actual source-driven queue on a real-time observation window:
regular residual-stack dynamics and all genuine departures agree jointly. -/
theorem source_window (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (BilateralRenewal.anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (BilateralRenewal.anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) i k)
    (n k : ℕ) (T S : ℝ) (hT : 0 ≤ T)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1)
    (hEndBefore : ((next^[k + 1]) ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1 ≤ S)
    (hEndAfter : S < (next ((next^[k + 1]) ((next^[n]) (LCFSTermination.sourceSample gaps)))).1.1.2.1) :
    ∃ actions : List Action,
      REvolution (LCFSStationaryStack.current gaps T) actions (LCFSStationaryStack.current gaps S) ∧
      (elapsed actions : ℝ) = S - T ∧
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T actions)) =
        (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc T S) := by
  let sample := (next^[n]) (LCFSTermination.sourceSample gaps)
  have heq : (next^[k + 1]) sample = (next^[n + (k + 1)]) (LCFSTermination.sourceSample gaps) := by
    dsimp only [sample]
    rw [← Function.iterate_add_apply, Nat.add_comm]
  obtain ⟨actions, hTrace, hStrict⟩ := cut_to_later_cut_strict sample
    (regular_iterate (source_regular gaps hGaps) n) T hBefore hAfter k S hEndBefore hEndAfter
  refine ⟨actions, ?_, ?_, ?_⟩
  · have hd := hTrace.dynamics
    rw [LCFSSourceReplay.cut_state gaps hGaps hStable hEmpty n T hBefore hAfter] at hd
    rw [heq, LCFSSourceReplay.cut_state gaps hGaps hStable hEmpty (n + (k + 1)) S
      (heq ▸ hEndBefore) (heq ▸ hEndAfter)] at hd
    exact hd
  · have hc := hTrace.clock_eq
    change S = T + (elapsed actions : ℝ) at hc
    linarith
  · have hw := trace_window hTrace (by
      intro event he
      exact (LCFSContinuingRecords.history_events_bounded gaps hGaps n event he).trans hBefore) hStrict
    have hend := LCFSObservationDepartures.recorded_eq_source_cut gaps hGaps hStable hEmpty hClears
      (n + (k + 1)) S (heq ▸ hEndBefore) (heq ▸ hEndAfter)
    rw [heq] at hw
    rw [hend, Measure.restrict_restrict measurableSet_Ioc] at hw
    have hi : Ioc T S ∩ Ioc 0 S = Ioc T S := by
      ext t
      simp only [mem_inter_iff, mem_Ioc]
      constructor
      · tauto
      · intro ht; exact ⟨ht, lt_of_le_of_lt hT ht.1, ht.2⟩
    change (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict
      (Ioc T S ∩ Ioc 0 S) = FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T actions)) at hw
    rw [hi] at hw
    exact hw.symm
end ButterflyQueues.LCFSWindowRecords