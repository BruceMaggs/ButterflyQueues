module
public import ButterflyQueues.FiniteCountingWindows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSRecordedDepartures
open LCFSEventIteration LCFSContinuingExplorer LCFSPacketParser LCFSContinuingPackets
  LCFSContinuingRecords LCFSDepartureCompleteness BilateralRenewal

def natDepartures (gaps : Gaps) : Measure ℝ :=
  FiniteCountingWindows.natMeasure (fun id : ℕ => LCFSSourcePaths.departure (anchor gaps) (id : ℤ))

theorem completion_times_canonical (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
    LCFSChronologicalDepartures.completionTimes history =
      ((ofHistory history).2.2.map Prod.fst).map (fun id : ℕ => LCFSSourcePaths.departure (anchor gaps) (id : ℤ)) := by
  dsimp only [LCFSChronologicalDepartures.completionTimes]
  rw [List.map_map]
  apply List.map_congr_left
  intro packet hp
  exact (source_invariants gaps hGaps n).2.completed packet hp

/-- The continuing history's departure events give exactly the source's
natural-indexed departure measure restricted at the current event clock. -/
theorem recorded_eq_nat_restrict (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ) :
    let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
    FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures history.2.2) =
      (natDepartures gaps).restrict (Iic history.2.1) := by
  classical
  let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
  let D (id : ℕ) := LCFSSourcePaths.departure (anchor gaps) (id : ℤ)
  let N := (ofHistory history).1
  have hMatch : LCFSChronologicalDepartures.completionTimes history =
      LCFSFiniteReconstruction.observedDepartures history.2.2 := (source_records gaps hGaps n).2
  have hCanonical := completion_times_canonical gaps hGaps n
  have hPerm : ((ofHistory history).2.2.map Prod.fst).Perm
      ((List.range N).filter (fun id => decide (D id ≤ history.2.1))) := completed_ids gaps hGaps hClears n
  calc
    FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures history.2.2) =
        FiniteCounting.counting (LCFSChronologicalDepartures.completionTimes history) := congrArg _ hMatch.symm
    _ = FiniteCounting.counting (((ofHistory history).2.2.map Prod.fst).map D) := congrArg _ hCanonical
    _ = FiniteCounting.counting (((List.range N).filter (fun id => decide (D id ≤ history.2.1))).map D) :=
      LCFSChildRelabel.counting_perm (hPerm.map D)
    _ = (FiniteCounting.counting ((List.range N).map D)).restrict (Iic history.2.1) :=
      FiniteCountingWindows.before (List.range N) D history.2.1
    _ = (natDepartures gaps).restrict (Iic history.2.1) :=
      (FiniteCountingWindows.nat_prefix D N history.2.1
        (fun id hId => unallocated_departure_gt_clock gaps hGaps n id hId)).symm

/-- The same exact agreement for the regular primitive trace realizing
the actual source history, with chronological order instead of stored order. -/
theorem trace_departures (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ) :
    ∃ actions : List LCFSStackReversal.Action,
      LCFSChronologicalTrace.Realizes LCFSChronologicalTrace.emptyHistory actions
        ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1 ∧
      FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures (LCFSTimedReversal.observe 0 actions)) =
        (natDepartures gaps).restrict (Iic (LCFSStackReversal.elapsed actions : ℝ)) := by
  obtain ⟨actions, hActions⟩ := LCFSContinuingExplorer.source_history_realizes gaps hGaps n
  refine ⟨actions, hActions, ?_⟩
  have hEvents := hActions.events_eq
  change ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.2 =
    (LCFSTimedReversal.observe 0 actions).reverse ++ [] at hEvents
  rw [List.append_nil] at hEvents
  have hClock := hActions.clock_eq
  change ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 = 0 + _ at hClock
  rw [zero_add] at hClock
  rw [← LCFSChronologicalDepartures.observed_reverse, ← hEvents]
  simpa only [hClock] using recorded_eq_nat_restrict gaps hGaps hClears n

end ButterflyQueues.LCFSRecordedDepartures
