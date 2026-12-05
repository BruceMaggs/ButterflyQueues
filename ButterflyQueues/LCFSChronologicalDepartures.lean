module
public import ButterflyQueues.LCFSChronologicalTrace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChronologicalDepartures
open LCFSEventIteration LCFSFiniteReconstruction LCFSChronologicalTrace

abbrev completionTimes (history : Queue.History) : List ℝ :=
  (LCFSPacketParser.ofHistory history).2.2.map (fun packet => packet.2.2)

def Matches (history : Queue.History) : Prop := completionTimes history = observedDepartures history.2.2

theorem consume_completion_times (time : ℝ) (state : LCFSPacketParser.State) (hPending : state.2.1 ≠ []) :
    ((LCFSPacketParser.consume (time, false) state).2.2.map (fun packet => packet.2.2)) =
      time :: state.2.2.map (fun packet => packet.2.2) := by
  rcases state with ⟨n, pending, completed⟩
  cases pending with
  | nil => exact False.elim (hPending rfl)
  | cons packet rest => simp only [LCFSPacketParser.consume_completion, List.map_cons]

@[simp] theorem observed_arrival (time : ℝ) (events : List LCFSTimedReversal.Event) :
    observedDepartures ((time, true) :: events) = observedDepartures events := rfl
@[simp] theorem observed_completion (time : ℝ) (events : List LCFSTimedReversal.Event) :
    observedDepartures ((time, false) :: events) = time :: observedDepartures events := rfl

theorem matches_initial : Matches Queue.initial := rfl

/-- Every actual completion event creates exactly its corresponding
packet-lifetime completion record, and arrivals create neither. -/
theorem matches_next (sample : LCFSTermination.Raw) (hCons : LCFSPacketParser.Consistent sample)
    (hMatch : Matches sample.1.1) : Matches (LCFSTermination.next sample).1.1 := by
  by_cases hDone : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, ite_eq_left hDone] using hMatch
  · by_cases hArrival : sample.2 < Queue.threshold sample.1.1
    · have hEvents : (LCFSTermination.next sample).1.1.2.2 =
          (sample.1.1.2.1 + sample.2, true) :: sample.1.1.2.2 := by
        simp [LCFSTermination.next, hDone, hArrival, eventMap, arrivalStep, swapLast, Queue.arrive]
      unfold Matches completionTimes
      rw [LCFSPacketParser.next_arrival sample hDone hArrival, LCFSPacketParser.consume_arrival, hEvents, observed_arrival]
      exact hMatch
    · have hPending : (LCFSPacketParser.ofHistory sample.1.1).2.1 ≠ [] := by
        intro hNil
        apply hDone
        change sample.1.1.1.length = 0
        rw [← hCons, hNil]
        rfl
      have hEvents : (LCFSTermination.next sample).1.1.2.2 =
          (sample.1.1.2.1 + Queue.threshold sample.1.1, false) :: sample.1.1.2.2 := by
        simp [LCFSTermination.next, hDone, hArrival, eventMap, completeStep, Queue.complete]
      unfold Matches completionTimes
      rw [LCFSPacketParser.next_completion sample hDone hArrival, consume_completion_times _ _ hPending,
        hEvents, observed_completion]
      exact congrArg (List.cons _) hMatch

theorem source_matches (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) (n : ℕ) :
    Matches ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  induction n with
  | zero => exact matches_initial
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact matches_next _ (LCFSPacketParser.source_consistent gaps hExists n) ih

/-- The event history's departure measure is the departure marginal of
its packet-lifetime measure, retaining all multiplicities. -/
theorem departure_marginal (history : Queue.History) (hMatch : Matches history) :
    (LCFSPacketLifetime.marked history).map Prod.snd = FiniteCounting.counting (observedDepartures history.2.2) := by
  unfold LCFSPacketLifetime.marked
  rw [← FiniteCounting.counting_map _ _ measurable_snd, List.map_map]
  exact congrArg FiniteCounting.counting hMatch

theorem observed_reverse (events : List LCFSTimedReversal.Event) :
    FiniteCounting.counting (observedDepartures events.reverse) = FiniteCounting.counting (observedDepartures events) := by
  unfold observedDepartures
  rw [List.filterMap_reverse]
  exact LCFSChildRelabel.counting_perm (List.reverse_perm _)

/-- Exact departure-time point-measure agreement between the actual
stopped chronological history and the original source-driven busy block. -/
theorem returned_departures (gaps : BilateralRenewal.Gaps)
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    FiniteCounting.counting (observedDepartures
      (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.2.2) =
      (LCFSPacketLifetime.sourceMarked gaps).map Prod.snd := by
  have hMatch : Matches (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1 :=
    source_matches gaps hExists (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))
  rw [← departure_marginal _ hMatch, LCFSPacketLifetime.returned_marked_eq_source gaps hExists]

/-- The finite source-driven busy period has an actual regular trace
with exactly the source-defined packet departure measure. -/
theorem busy_trace (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hExists : ∃ n, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) 0 n) :
    ∃ actions : List LCFSStackReversal.Action,
      LCFSRegularTrace.REvolution [] actions [] ∧
      (LCFSStackReversal.elapsed actions : ℝ) = LCFSSourcePaths.departure (BilateralRenewal.anchor gaps) 0 ∧
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe 0 actions)) =
        (LCFSPacketLifetime.sourceMarked gaps).map Prod.snd := by
  obtain ⟨actions, hActions⟩ := source_history_realizes gaps hGaps (LCFSTermination.returnIndex (LCFSTermination.sourceSample gaps))
  change Realizes emptyHistory actions (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1 at hActions
  have hEmpty : (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.1 = [] := by
    obtain ⟨n, hn, _⟩ := LCFSTermination.source_busy_terminates gaps hExists
    exact List.length_eq_zero_iff.mp (LCFSTermination.returnIndex_spec ⟨n, hn⟩).1
  refine ⟨actions, ?_, ?_, ?_⟩
  · simpa only [emptyHistory, hEmpty] using hActions.dynamics
  · have hClock := hActions.clock_eq
    change (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.2.1 = 0 + _ at hClock
    rw [zero_add] at hClock
    exact hClock.symm.trans (LCFSTermination.returned_source_time gaps hExists)
  · have hEvents := hActions.events_eq
    change (LCFSTermination.returned (LCFSTermination.sourceSample gaps)).1.1.2.2 =
      (LCFSTimedReversal.observe 0 actions).reverse ++ [] at hEvents
    rw [List.append_nil] at hEvents
    rw [← observed_reverse, ← hEvents]
    exact returned_departures gaps hExists

end ButterflyQueues.LCFSChronologicalDepartures
