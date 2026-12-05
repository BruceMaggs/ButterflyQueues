module
public import ButterflyQueues.LCFSPalmLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSPopulationCut
open LCFSResidualStack LCFSEventIteration LCFSContinuingExplorer LCFSContinuingClock
  LCFSPacketParser LCFSContinuingPackets LCFSContinuingRecords LCFSDepartureCompleteness BilateralRenewal

theorem source_last_epoch (gaps : Gaps) (n : ℕ) :
    anchor gaps (((ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 : ℤ) - 1) ≤
      ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  let current := (trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)
  have hClock : SourceClock gaps current := source_clock_iterate gaps n
  have hCount : (ofHistory current.1.1.1).1 = current.2 := tracked_parser_count _ 1 rfl n
  have hLast := hClock.last_epoch
  rw [← hCount] at hLast
  have hFst : current.1 = (next^[n]) (LCFSTermination.sourceSample gaps) := tracked_iterate_fst _ 1 n
  rwa [hFst] at hLast

/-- An unfinished packet remains unfinished throughout the whole open
interval up to the explorer's next actual event, not just at its clock. -/
theorem pending_departure_gt_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ)
    (T : ℝ) (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1)
    (packet : Pending) (hp : packet ∈ (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).2.1) :
    T < LCFSSourcePaths.departure (anchor gaps) (packet.1 : ℤ) := by
  let sample := (next^[n]) (LCFSTermination.sourceSample gaps)
  have hInvariant := (source_invariants gaps hGaps n).2
  have hFaithful := (source_invariants gaps hGaps n).1
  have hWork := hInvariant.work
  have hStack : sample.1.1.1 ≠ [] := by
    intro he
    have hCon := (source_records gaps hGaps n).1
    change (ofHistory sample.1.1).2.1.length = sample.1.1.1.length at hCon
    rw [he] at hCon
    have hEmpty : (ofHistory sample.1.1).2.1 = [] := List.length_eq_zero_iff.mp hCon
    rw [hEmpty] at hp
    cases hp
  obtain ⟨r, rest, hs⟩ := List.exists_cons_of_ne_nil hStack
  have hThreshold : Queue.threshold sample.1.1 = (r : ℝ) := by
    unfold Queue.threshold LCFSClockRestart.serviceThreshold
    rw [hs]
    rfl
  have hNext := LCFSObservationCut.next_clock_le_completion sample hStack
  rw [hThreshold] at hNext
  have hGap : T - sample.1.1.2.1 < (r : ℝ) := by linarith
  have hw : LCFSPacketLifetime.WorkMatches ((ofHistory sample.1.1).1 : ℝ)
      sample.1.1.2.1 (ofHistory sample.1.1).2.1 (r :: rest) := by
    rw [← hs]
    exact hWork
  have hDeadline := LCFSPacketLifetime.preemption_before_deadlines _ _ (T - sample.1.1.2.1)
    _ r rest hw hGap packet hp
  rw [hFaithful.1 packet hp] at hDeadline
  have hId := pending_id_lt _ packet hp
  have hCount := busyCount_ge_of_noClear (anchor gaps) packet.1 _ hId
    (hInvariant.noClear packet hp) (hClears packet.1)
  change (ofHistory sample.1.1).1 - packet.1 ≤ LCFSSourcePaths.busyCount (anchor gaps) (packet.1 : ℤ) at hCount
  have hNat : (ofHistory sample.1.1).1 ≤ packet.1 + LCFSSourcePaths.busyCount (anchor gaps) (packet.1 : ℤ) := by omega
  have hReal : ((ofHistory sample.1.1).1 : ℝ) ≤
      (packet.1 : ℝ) + LCFSSourcePaths.busyCount (anchor gaps) (packet.1 : ℤ) := by exact_mod_cast hNat
  unfold LCFSSourcePaths.departure
  linarith

/-- Exactly the allocated identities whose genuine departures lie after
the cut remain on the actual LCFS stack. -/
theorem pending_ids_at_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ)
    (T : ℝ) (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1) :
    let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
    ((ofHistory history).2.1.map Prod.fst).Perm
      ((List.range (ofHistory history).1).filter (fun id : ℕ => decide (T < LCFSSourcePaths.departure (anchor gaps) (id : ℤ)))) := by
  classical
  let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
  have hNodup : ((ofHistory history).2.1.map Prod.fst).Nodup := (identities_nodup history.2.2).of_append_left
  apply (List.perm_ext_iff_of_nodup hNodup (List.nodup_range.filter _)).mpr
  intro id
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hMem
    obtain ⟨packet, hp, hId⟩ := List.mem_map.mp hMem
    subst id
    exact ⟨pending_id_lt history packet hp, pending_departure_gt_cut gaps hGaps hClears n T hAfter packet hp⟩
  · rintro ⟨hId, hTime⟩
    have hAllocated := (allocated_parse history.2.2).mem_iff.mpr (List.mem_range.mpr hId)
    rcases List.mem_append.mp hAllocated with hPending | hCompleted
    · exact hPending
    · obtain ⟨packet, hp, hEq⟩ := List.mem_map.mp hCompleted
      have hBound := completed_time_le gaps hGaps n packet hp
      rw [(source_invariants gaps hGaps n).2.completed packet hp, hEq] at hBound
      exact False.elim (not_lt_of_ge (hBound.trans hBefore) hTime)

/-- The allocated arrival prefix is exactly the set of nonnegative
source identities that have arrived by this observation cut. -/
theorem arrival_before_cut_iff (gaps : Gaps) (n : ℕ) (T : ℝ)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1) (id : ℕ) :
    anchor gaps (id : ℤ) ≤ T ↔ id < (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 := by
  have hNext : T < anchor gaps ((ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 : ℤ) := by
    have hb := LCFSObservationCut.next_clock_le_arrival ((next^[n]) (LCFSTermination.sourceSample gaps))
    rw [source_next_epoch gaps n] at hb
    exact hAfter.trans_le hb
  constructor
  · intro hArrival
    by_contra hn
    have hId : (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 ≤ id := by omega
    have ho := anchor_monotone gaps (show ((ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 : ℤ) ≤ id by exact_mod_cast hId)
    linarith
  · intro hId
    have ho := anchor_monotone gaps (show (id : ℤ) ≤ ((ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 : ℤ) - 1 by omega)
    exact ho.trans ((source_last_epoch gaps n).trans hBefore)

theorem cut_stack_length (sample : LCFSTermination.Raw) (T : ℝ)
    (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1) :
    (LCFSObservationCut.history sample T).1.length = sample.1.1.1.length := by
  cases hs : sample.1.1.1 with
  | nil => simp [LCFSObservationCut.history, hs, serve]
  | cons r rest =>
    rw [(LCFSObservationRestart.cut_stack_cons sample T hBefore hAfter hs).1]
    rfl

/-- The actual causal residual-stack population equals the number of
admitted source packets whose genuine departure lies after the cut. -/
theorem current_length_prefix (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ)
    (T : ℝ) (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1) :
    (LCFSStationaryStack.current gaps T).length =
      ((List.range (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1).filter
        (fun id : ℕ => decide (T < LCFSSourcePaths.departure (anchor gaps) (id : ℤ)))).length := by
  classical
  have hPerm := pending_ids_at_cut gaps hGaps hClears n T hBefore hAfter
  have hCount := hPerm.length_eq
  rw [List.length_map] at hCount
  calc
    _ = (LCFSObservationCut.history ((next^[n]) (LCFSTermination.sourceSample gaps)) T).1.length :=
      congrArg List.length (LCFSSourceReplay.cut_state gaps hGaps hStable hEmpty n T hBefore hAfter).symm
    _ = ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.1.length := cut_stack_length _ T hBefore hAfter
    _ = (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).2.1.length := (source_records gaps hGaps n).1.symm
    _ = _ := hCount
end ButterflyQueues.LCFSPopulationCut
