module
public import ButterflyQueues.LCFSCompletionComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSDepartureRanks
open BilateralRenewal LCFSContinuingExplorer LCFSPacketParser

def raw (gaps : Gaps) (n : ℕ) := (next^[n]) (LCFSTermination.sourceSample gaps)
def completed (gaps : Gaps) (n : ℕ) := (ofHistory (raw gaps n).1.1).2.2

/-- The kth chronological LCFS completion is the first event history
containing k+1 completed records. Absent completions are padded by top. -/
def departure (gaps : Gaps) (k : ℕ) : ArrivalTime := by
  classical
  exact if h : ∃ n, k < (completed gaps n).length then
    ((raw gaps (Nat.find h)).1.1.2.1 : ℝ) else ⊤

theorem exists_completed_prefix (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (k : ℕ) :
    ∃ n, k < (completed gaps n).length := by
  classical
  obtain ⟨T, hT⟩ := (Set.finite_range (fun j : Fin (k + 1) =>
    LCFSSourcePaths.departure (anchor gaps) (j.val : ℤ))).bddAbove
  obtain ⟨n, hn⟩ := LCFSContinuingClock.source_covers_time gaps hGaps hFuture T
  have hSubset : List.range (k + 1) ⊆ (completed gaps n).map Prod.fst := by
    intro j hj
    have hjk := List.mem_range.mp hj
    apply (LCFSDepartureCompleteness.completed_iff_departure_le gaps hGaps hClears n j).mpr
    exact (hT (Set.mem_range.mpr ⟨⟨j, hjk⟩, rfl⟩)).trans hn
  have hLength := List.nodup_range.length_le_of_subset hSubset
  simp only [List.length_range, List.length_map] at hLength
  exact ⟨n, by omega⟩

theorem departure_ne_top (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (k : ℕ) :
    departure gaps k ≠ ⊤ := by
  classical
  simp only [departure, dite_eq_left (exists_completed_prefix gaps hGaps hFuture hClears k),
    ne_eq, WithTop.coe_ne_top, not_false_eq_true]

theorem clock_monotone (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) :
    Monotone (fun n => (raw gaps n).1.1.2.1) := by
  apply monotone_nat_of_le_succ
  intro n
  change (raw gaps n).1.1.2.1 ≤ (raw gaps (n + 1)).1.1.2.1
  unfold raw
  rw [Function.iterate_succ_apply']
  exact LCFSObservationCut.next_clock_mono _
    (regular_iterate (LCFSChronologicalTrace.source_regular gaps hGaps) n)

theorem completed_prefix_at_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (n m : ℕ) (T : ℝ) (hn : (raw gaps n).1.1.2.1 ≤ T)
    (hBefore : (raw gaps m).1.1.2.1 ≤ T)
    (hAfter : T < (next (raw gaps m)).1.1.2.1) :
    (completed gaps n).length ≤
      ((List.range (ofHistory (raw gaps m).1.1).1).filter (fun j : ℕ => decide
        (LCFSSourcePaths.departure (anchor gaps) (j : ℤ) ≤ T))).length := by
  classical
  have hd : ((completed gaps n).map Prod.fst).Nodup :=
    (identities_nodup (raw gaps n).1.1.2.2).of_append_right
  have hs : (completed gaps n).map Prod.fst ⊆
      (List.range (ofHistory (raw gaps m).1.1).1).filter (fun j : ℕ => decide
        (LCFSSourcePaths.departure (anchor gaps) (j : ℤ) ≤ T)) := by
    intro j hj
    obtain ⟨packet, hp, rfl⟩ := List.mem_map.mp hj
    have hDone := LCFSContinuingRecords.completed_time_le gaps hGaps n packet hp
    have hFaith := (LCFSContinuingPackets.source_invariants gaps hGaps n).2.completed packet hp
    have hDT : LCFSSourcePaths.departure (anchor gaps) (packet.1 : ℤ) ≤ T := by
      rw [← hFaith]
      exact hDone.trans hn
    have hA : anchor gaps (packet.1 : ℤ) ≤ T :=
      (LCFSSourcePaths.departure_gt_arrival (anchor gaps) (packet.1 : ℤ)).le.trans hDT
    have hId := (LCFSPopulationCut.arrival_before_cut_iff gaps m T hBefore hAfter packet.1).mp hA
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hId, by simpa using hDT⟩
  simpa only [List.length_map] using hd.length_le_of_subset hs

theorem fifo_le_history_clock (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n k : ℕ) (hDone : k < (completed gaps n).length) :
    fifoDeparture (fun j : ℕ => anchor gaps (j : ℤ)) k ≤ (raw gaps n).1.1.2.1 := by
  let T := (raw gaps n).1.1.2.1
  have hT : 0 ≤ T := by
    have h := clock_monotone gaps hGaps (Nat.zero_le n)
    exact h
  obtain ⟨m, hmBefore, hmAfter⟩ := LCFSObservationCut.exists_straddling gaps hGaps hFuture T hT
  obtain ⟨i, hi⟩ := LCFSStationaryStack.exists_bracket gaps hStable hFuture T
  apply LCFSCompletionComparison.fifo_rank_le_cut gaps hGaps hStable hEmpty hClears m T
    hmBefore hmAfter i hi k
  exact hDone.trans_le (completed_prefix_at_cut gaps hGaps n m T le_rfl hmBefore hmAfter)

/-- The actual source-driven chronological LCFS output, rather than an
abstract feasible service trace, has departures no earlier than FIFO. -/
theorem fifo_le_departure (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (k : ℕ) :
    fifoDepartureTime (fun j : ℕ => (anchor gaps (j : ℤ) : ArrivalTime)) k ≤
      departure gaps k := by
  classical
  unfold departure
  split_ifs with h
  · rw [fifoDepartureTime_coe]
    exact WithTop.coe_le_coe.mpr
      (fifo_le_history_clock gaps hGaps hFuture hStable hEmpty hClears (Nat.find h) k (Nat.find_spec h))
  · exact le_top

theorem departure_monotone (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) :
    Monotone (departure gaps) := by
  classical
  intro k l hkl
  by_cases hl : ∃ n, l < (completed gaps n).length
  · have hk : ∃ n, k < (completed gaps n).length :=
      ⟨Nat.find hl, hkl.trans_lt (Nat.find_spec hl)⟩
    have hIndex : Nat.find hk ≤ Nat.find hl :=
      Nat.find_min' hk (hkl.trans_lt (Nat.find_spec hl))
    unfold departure
    rw [dite_eq_left hk, dite_eq_left hl]
    exact WithTop.coe_le_coe.mpr (clock_monotone gaps hGaps hIndex)
  · simp only [departure, dite_eq_right hl]
    exact le_top

theorem fifo_shift (arrival : ℕ → ℝ) (hFirst : 0 ≤ arrival 0)
    (offset : ℝ) (hOffset : 0 ≤ offset) (k : ℕ) :
    fifoDeparture (fun j => arrival j + offset) k = fifoDeparture arrival k + offset := by
  induction k with
  | zero =>
    simp only [fifoDeparture_zero, max_eq_left hFirst,
      max_eq_left (add_nonneg hFirst hOffset)]
    ring
  | succ k ih =>
    rw [fifoDeparture_succ, fifoDeparture_succ, ih, max_add_add_right]
    ring

/-- Translation allows the empty queue's first arrival to occur at any
nonnegative real time, as required for routed external Poisson streams. -/
theorem fifo_le_shifted_departure (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (offset : ℝ) (hOffset : 0 ≤ offset) (k : ℕ) :
    fifoDepartureTime (fun j : ℕ => (anchor gaps (j : ℤ) + offset : ArrivalTime)) k ≤
      departure gaps k + (offset : ArrivalTime) := by
  simp only [← WithTop.coe_add]
  rw [fifoDepartureTime_coe, fifo_shift _ (by simp [anchor_zero]) offset hOffset]
  simpa only [fifoDepartureTime_coe, WithTop.coe_add, add_comm] using
    (add_le_add_right (fifo_le_departure gaps hGaps hFuture hStable hEmpty hClears k)
      (offset : ArrivalTime))
end ButterflyQueues.LCFSDepartureRanks
