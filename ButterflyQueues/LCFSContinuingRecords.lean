module
public import ButterflyQueues.LCFSContinuingPackets

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSContinuingRecords
open LCFSResidualStack LCFSEventIteration LCFSContinuingExplorer LCFSContinuingClock LCFSChronologicalTrace LCFSPacketParser

theorem consistent_next (sample : LCFSTermination.Raw) (hReg : RegularRaw sample) (h : Consistent sample) :
    Consistent (next sample) := by
  by_cases hd : LCFSTermination.done sample
  · have hEmpty : sample.1.1.1 = [] := List.length_eq_zero_iff.mp hd
    have hPending : (ofHistory sample.1.1).2.1 = [] := by
      apply List.length_eq_zero_iff.mp
      rw [h, hEmpty]
      rfl
    change (ofHistory (next sample).1.1).2.1.length = (next sample).1.1.1.length
    rw [LCFSContinuingPackets.parser_arrival (Or.inl hd : arrives sample), consume_arrival,
      next_arrival (Or.inl hd : arrives sample)]
    change ((ofHistory sample.1.1).2.1).length + 1 = (1 :: serve (Real.toNNReal sample.2) sample.1.1.1).length
    rw [hPending, hEmpty]
    rfl
  · rw [next_eq_busy hd]
    exact LCFSPacketParser.consistent_next sample h hReg.gap_nonneg

theorem matches_next (sample : LCFSTermination.Raw) (hCons : Consistent sample)
    (h : LCFSChronologicalDepartures.Matches sample.1.1) : LCFSChronologicalDepartures.Matches (next sample).1.1 := by
  by_cases hd : LCFSTermination.done sample
  · have hEvents : (next sample).1.1.2.2 = (sample.1.1.2.1 + sample.2, true) :: sample.1.1.2.2 := by
      rw [next_arrival (Or.inl hd : arrives sample)]
      rfl
    unfold LCFSChronologicalDepartures.Matches LCFSChronologicalDepartures.completionTimes
    rw [LCFSContinuingPackets.parser_arrival (Or.inl hd : arrives sample), consume_arrival,
      hEvents, LCFSChronologicalDepartures.observed_arrival]
    exact h
  · rw [next_eq_busy hd]
    exact LCFSChronologicalDepartures.matches_next sample hCons h

theorem source_records (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    Consistent ((next^[n]) (LCFSTermination.sourceSample gaps)) ∧
    LCFSChronologicalDepartures.Matches ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  induction n with
  | zero => exact ⟨rfl, LCFSChronologicalDepartures.matches_initial⟩
  | succ n ih =>
    have hReg := regular_iterate (source_regular gaps hGaps) n
    rw [Function.iterate_succ_apply']
    exact ⟨consistent_next _ hReg ih.1, matches_next _ ih.1 ih.2⟩

theorem positive_next (sample : LCFSTermination.Raw) (h : ∀ r ∈ sample.1.1.1, 0 < r) :
    ∀ r ∈ (next sample).1.1.1, 0 < r := by
  classical
  by_cases ha : arrives sample
  · rw [next_arrival ha]
    change ∀ r ∈ 1 :: serve (Real.toNNReal sample.2) sample.1.1.1, 0 < r
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact zero_lt_one
    · exact LCFSPastReset.serve_positive h _ r hr
  · rw [next_completion ha]
    intro r hr
    exact h r (List.mem_of_mem_drop hr)

theorem source_positive (gaps : BilateralRenewal.Gaps) (n : ℕ) :
    ∀ r ∈ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.1, 0 < r := by
  induction n with
  | zero =>
    intro r hr
    change r ∈ [1] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact zero_lt_one
  | succ n ih => rw [Function.iterate_succ_apply']; exact positive_next _ ih

/-- Every primitive boundary event occurs between the trace's initial
clock and its final clock, including events at service boundaries. -/
theorem observe_bounds (clock : ℝ) (actions : List LCFSStackReversal.Action)
    {event : LCFSTimedReversal.Event} (hEvent : event ∈ LCFSTimedReversal.observe clock actions) :
    clock ≤ event.1 ∧ event.1 ≤ clock + (LCFSStackReversal.elapsed actions : ℝ) := by
  induction actions generalizing clock with
  | nil => exact False.elim (List.not_mem_nil hEvent)
  | cons action actions ih =>
    have hParts := List.mem_append.mp hEvent
    rcases hParts with hHead | hTail
    · have hEq : event.1 = clock := by
        cases action with
        | service duration => exact False.elim (List.not_mem_nil hHead)
        | arrival => exact congrArg Prod.fst (List.mem_singleton.mp hHead)
        | departure => exact congrArg Prod.fst (List.mem_singleton.mp hHead)
      rw [hEq]
      exact ⟨le_rfl, le_add_of_nonneg_right (NNReal.coe_nonneg _)⟩
    · have hBounds := ih (clock + (action.duration : ℝ)) hTail
      constructor
      · exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans hBounds.1
      · simpa only [LCFSStackReversal.elapsed_cons, NNReal.coe_add, add_assoc] using hBounds.2

theorem history_events_bounded (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    ∀ event ∈ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.2,
      event.1 ≤ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  obtain ⟨actions, hActions⟩ := LCFSContinuingExplorer.source_history_realizes gaps hGaps n
  intro event hEvent
  have hEvents := hActions.events_eq
  change ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.2 =
    (LCFSTimedReversal.observe 0 actions).reverse ++ [] at hEvents
  rw [List.append_nil] at hEvents
  rw [hEvents, List.mem_reverse] at hEvent
  have hUpper := (observe_bounds 0 actions hEvent).2
  have hClock := hActions.clock_eq
  change ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 = 0 + _ at hClock
  rwa [← hClock] at hUpper

theorem observed_departure_mem {events : List LCFSTimedReversal.Event} {time : ℝ}
    (h : time ∈ LCFSFiniteReconstruction.observedDepartures events) : ∃ event ∈ events, event.1 = time := by
  obtain ⟨⟨t, kind⟩, hEvent, hTime⟩ := List.mem_filterMap.mp h
  cases kind with
  | true => cases hTime
  | false => exact ⟨(t, false), hEvent, Option.some.inj hTime⟩

/-- Every completed record is a genuine departure no later than the
current chronological event clock. -/
theorem completed_time_le (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ)
    (packet : LCFSPacketParser.Packet)
    (hPacket : packet ∈ (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).2.2) :
    packet.2.2 ≤ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  have hTimes := (source_records gaps hGaps n).2
  have hMem : packet.2.2 ∈ LCFSChronologicalDepartures.completionTimes
      ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := List.mem_map.mpr ⟨packet, hPacket, rfl⟩
  rw [hTimes] at hMem
  obtain ⟨event, hEvent, hEq⟩ := observed_departure_mem hMem
  rw [← hEq]
  exact history_events_bounded gaps hGaps n event hEvent

end ButterflyQueues.LCFSContinuingRecords
