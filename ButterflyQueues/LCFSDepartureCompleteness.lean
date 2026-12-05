module
public import ButterflyQueues.LCFSContinuingRecords

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSDepartureCompleteness
open LCFSResidualStack LCFSEventIteration LCFSContinuingExplorer LCFSContinuingClock
  LCFSPacketParser LCFSContinuingRecords LCFSContinuingPackets BilateralRenewal

theorem pending_id_lt (history : Queue.History) (packet : Pending) (hp : packet ∈ (ofHistory history).2.1) :
    packet.1 < (ofHistory history).1 := by
  apply identity_lt history.2.2 packet.1
  change packet.1 ∈ ((ofHistory history).2.1.map Prod.fst ++ (ofHistory history).2.2.map Prod.fst)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨packet, hp, rfl⟩)

theorem completed_id_lt (history : Queue.History) (packet : Packet) (hp : packet ∈ (ofHistory history).2.2) :
    packet.1 < (ofHistory history).1 := by
  apply identity_lt history.2.2 packet.1
  change packet.1 ∈ ((ofHistory history).2.1.map Prod.fst ++ (ofHistory history).2.2.map Prod.fst)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨packet, hp, rfl⟩)

/-- A positive residual prefix puts every unfinished packet strictly
before its current busy-block deadline. -/
theorem work_time_lt (count time : ℝ) (pending : List Pending) (stack : LCFSResidualStack.State)
    (hWork : LCFSPacketLifetime.WorkMatches count time pending stack)
    (hPositive : ∀ r ∈ stack, 0 < r) (packet : Pending) (hp : packet ∈ pending) :
    time < packet.2 + count - packet.1 := by
  induction pending generalizing time stack with
  | nil => simp at hp
  | cons p pending ih =>
    cases stack with
    | nil => exact False.elim hWork
    | cons r rest =>
      rcases List.mem_cons.mp hp with rfl | hp
      · have hr : (0 : ℝ) < r := hPositive r (List.mem_cons_self ..)
        have hEq := hWork.1
        linarith
      · have hTail := ih (time + r) rest hWork.2
          (fun s hs => hPositive s (List.mem_cons_of_mem _ hs)) hp
        exact (le_add_of_nonneg_right (NNReal.coe_nonneg r)).trans_lt hTail

/-- No earlier clearing boundary prevents a pending packet's true
lifetime from ending before its current arrival-count deadline. -/
theorem busyCount_ge_of_noClear (arrival : ℤ → ℝ) (id count : ℕ) (hId : id < count)
    (hNoClear : LCFSPacketLifetime.NoClear arrival id count)
    (hExists : ∃ n, LCFSSourcePaths.Clears arrival (id : ℤ) n) :
    count - id ≤ LCFSSourcePaths.busyCount arrival (id : ℤ) := by
  by_contra hNot
  have hBefore := hNoClear (id + LCFSSourcePaths.busyCount arrival (id : ℤ))
    (by have := LCFSSourcePaths.busyCount_positive arrival (id : ℤ); omega) (by omega)
  have hStop := (LCFSSourcePaths.busyCount_spec arrival (id : ℤ) hExists).1
  unfold LCFSSourcePaths.departure at hStop
  simp only [Nat.cast_add] at hBefore
  linarith

theorem pending_departure_gt_clock (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ)
    (packet : Pending) (hp : packet ∈ (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).2.1) :
    ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 <
      LCFSSourcePaths.departure (anchor gaps) (packet.1 : ℤ) := by
  have hInvariant := (source_invariants gaps hGaps n).2
  have hFaithful := (source_invariants gaps hGaps n).1
  have hDeadline := work_time_lt _ _ _ _ hInvariant.work (source_positive gaps n) packet hp
  rw [hFaithful.1 packet hp] at hDeadline
  have hId := pending_id_lt _ packet hp
  have hCount := busyCount_ge_of_noClear (anchor gaps) packet.1 _ hId (hInvariant.noClear packet hp) (hClears packet.1)
  have hNat : (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 ≤
      packet.1 + LCFSSourcePaths.busyCount (anchor gaps) (packet.1 : ℤ) := by omega
  have hReal : ((ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 : ℝ) ≤
      (packet.1 : ℝ) + LCFSSourcePaths.busyCount (anchor gaps) (packet.1 : ℤ) := by exact_mod_cast hNat
  unfold LCFSSourcePaths.departure
  linarith

theorem unallocated_departure_gt_clock (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n id : ℕ)
    (hId : (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 ≤ id) :
    ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 < LCFSSourcePaths.departure (anchor gaps) (id : ℤ) := by
  have hEpoch := source_next_epoch gaps n
  have hNonneg := (regular_iterate (LCFSChronologicalTrace.source_regular gaps hGaps) n).gap_nonneg
  have hFirst : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤
      anchor gaps ((ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 : ℤ) := by linarith
  exact (hFirst.trans (anchor_monotone gaps (by exact_mod_cast hId))).trans_lt
    (LCFSSourcePaths.departure_gt_arrival (anchor gaps) (id : ℤ))

/-- Completed packet identities are exactly the admitted identities
whose true source-defined departure epochs are at or before the clock. -/
theorem completed_ids (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ) :
    let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
    (ofHistory history).2.2.map Prod.fst |>.Perm
      ((List.range (ofHistory history).1).filter (fun id => decide
        (LCFSSourcePaths.departure (anchor gaps) (id : ℤ) ≤ history.2.1))) := by
  classical
  let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
  have hNodup : ((ofHistory history).2.2.map Prod.fst).Nodup := (identities_nodup history.2.2).of_append_right
  apply (List.perm_ext_iff_of_nodup hNodup (List.nodup_range.filter _)).mpr
  intro id
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hMem
    obtain ⟨packet, hp, hId⟩ := List.mem_map.mp hMem
    subst id
    refine ⟨completed_id_lt history packet hp, ?_⟩
    rw [← (source_invariants gaps hGaps n).2.completed packet hp]
    exact completed_time_le gaps hGaps n packet hp
  · rintro ⟨hId, hTime⟩
    have hAllocated := (allocated_parse history.2.2).mem_iff.mpr (List.mem_range.mpr hId)
    rcases List.mem_append.mp hAllocated with hPending | hCompleted
    · obtain ⟨packet, hp, hEq⟩ := List.mem_map.mp hPending
      have hFuture := pending_departure_gt_clock gaps hGaps hClears n packet hp
      rw [hEq] at hFuture
      exact False.elim ((not_le_of_gt hFuture) hTime)
    · exact hCompleted

/-- Completeness has no admission-count restriction: any natural-indexed
source packet departing by the clock is already recorded as completed. -/
theorem completed_iff_departure_le (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n id : ℕ) :
    id ∈ (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).2.2.map Prod.fst ↔
      LCFSSourcePaths.departure (anchor gaps) (id : ℤ) ≤ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  have hMem := (completed_ids gaps hGaps hClears n).mem_iff (a := id)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hMem
  rw [hMem]
  constructor
  · exact And.right
  · intro hTime
    refine ⟨?_, hTime⟩
    by_contra hNot
    exact (not_le_of_gt (unallocated_departure_gt_clock gaps hGaps n id (le_of_not_gt hNot))) hTime

end ButterflyQueues.LCFSDepartureCompleteness
