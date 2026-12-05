module
public import ButterflyQueues.LCFSContinuingClock

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSContinuingPackets
open LCFSEventIteration LCFSContinuingExplorer LCFSContinuingClock LCFSChronologicalTrace LCFSPacketParser

theorem parser_arrival {sample : LCFSTermination.Raw} (ha : arrives sample) :
    ofHistory (next sample).1.1 = consume (sample.1.1.2.1 + sample.2, true) (ofHistory sample.1.1) := by
  rw [next_arrival ha]
  rfl

theorem parser_completion {sample : LCFSTermination.Raw} (ha : ¬arrives sample) :
    ofHistory (next sample).1.1 = consume (sample.1.1.2.1 + Queue.threshold sample.1.1, false) (ofHistory sample.1.1) := by
  rw [next_completion ha]
  rfl

theorem completion_count (time : ℝ) (state : LCFSPacketParser.State) : (consume (time, false) state).1 = state.1 := by
  simp only [consume, Bool.false_eq_true, ite_false]
  split_ifs <;> rfl

theorem tracked_parser_count (sample : LCFSTermination.Raw) (count : ℕ) (h : (ofHistory sample.1.1).1 = count) (n : ℕ) :
    (ofHistory ((trackedNext^[n]) (sample, count)).1.1.1).1 = ((trackedNext^[n]) (sample, count)).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let current := (trackedNext^[n]) (sample, count)
    change (ofHistory current.1.1.1).1 = current.2 at ih
    rw [Function.iterate_succ_apply']
    change (ofHistory (trackedNext current).1.1.1).1 = (trackedNext current).2
    classical
    by_cases ha : arrives current.1
    · rw [trackedNext, ite_eq_left ha]
      change (ofHistory (next current.1).1.1).1 = current.2 + 1
      rw [parser_arrival ha, consume_arrival]
      exact congrArg (fun n => n + 1) ih
    · rw [trackedNext, ite_eq_right ha]
      change (ofHistory (next current.1).1.1).1 = current.2
      rw [parser_completion ha, completion_count]
      exact ih

/-- The parser's allocated arrival identities agree with the continuing
source clock at every finite event index, also across idle resets. -/
theorem source_next_epoch (gaps : BilateralRenewal.Gaps) (n : ℕ) :
    let sample := (next^[n]) (LCFSTermination.sourceSample gaps)
    sample.1.1.2.1 + sample.2 = BilateralRenewal.anchor gaps ((ofHistory sample.1.1).1 : ℤ) := by
  let current := (trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)
  have hClock : SourceClock gaps current := source_clock_iterate gaps n
  have hCount : (ofHistory current.1.1.1).1 = current.2 := tracked_parser_count _ 1 rfl n
  have hEpoch := hClock.next_epoch
  rw [← hCount] at hEpoch
  have hFst : current.1 = (next^[n]) (LCFSTermination.sourceSample gaps) := tracked_iterate_fst _ 1 n
  rwa [hFst] at hEpoch

theorem faithful_next (arrival : ℕ → ℝ) (sample : LCFSTermination.Raw)
    (h : FaithfulArrivals arrival (ofHistory sample.1.1))
    (hEpoch : sample.1.1.2.1 + sample.2 = arrival (ofHistory sample.1.1).1) :
    FaithfulArrivals arrival (ofHistory (next sample).1.1) := by
  classical
  by_cases ha : arrives sample
  · rw [parser_arrival ha]
    exact faithful_consume arrival _ _ h (fun _ => hEpoch)
  · rw [parser_completion ha]
    exact faithful_consume arrival _ _ h (by simp)

/-- The existing lifetime/work invariant also survives the restart after
an empty busy period; new arrivals retain their true source identity. -/
theorem invariant_next (arrival : ℤ → ℝ) (sample : LCFSTermination.Raw)
    (h : LCFSPacketLifetime.Invariant arrival sample.1.1)
    (hFaithful : FaithfulArrivals (fun id => arrival (id : ℤ)) (ofHistory sample.1.1))
    (hEpoch : sample.1.1.2.1 + sample.2 = arrival ((ofHistory sample.1.1).1 : ℤ))
    (hGap : 0 ≤ sample.2) : LCFSPacketLifetime.Invariant arrival (next sample).1.1 := by
  by_cases hd : LCFSTermination.done sample
  · have hEmpty : sample.1.1.1 = [] := List.length_eq_zero_iff.mp hd
    have hPending : (ofHistory sample.1.1).2.1 = [] := by
      have hw := h.work
      rw [hEmpty] at hw
      cases hp : (ofHistory sample.1.1).2.1 with
      | nil => rfl
      | cons p rest => rw [hp] at hw; exact False.elim hw
    have hParser := parser_arrival (Or.inl hd : arrives sample)
    have hRaw := next_arrival (Or.inl hd : arrives sample)
    constructor
    · rw [hParser, consume_arrival]
      change LCFSPacketLifetime.WorkMatches (((ofHistory sample.1.1).1 + 1 : ℕ) : ℝ)
        (next sample).1.1.2.1 (((ofHistory sample.1.1).1, sample.1.1.2.1 + sample.2) :: (ofHistory sample.1.1).2.1)
        (next sample).1.1.1
      rw [hRaw, hPending]
      change LCFSPacketLifetime.WorkMatches _ (sample.1.1.2.1 + sample.2) [_]
        (1 :: LCFSResidualStack.serve (Real.toNNReal sample.2) sample.1.1.1)
      rw [hEmpty]
      constructor
      · simp only [NNReal.coe_one, Nat.cast_add, Nat.cast_one]
        ring
      · trivial
    · rw [hParser, consume_arrival, hPending]
      intro packet hp
      rcases List.mem_cons.mp hp with rfl | hp
      · intro k hk hk'
        omega
      · exact False.elim (List.not_mem_nil hp)
    · rw [hParser, consume_arrival]
      exact h.completed
  · rw [next_eq_busy hd]
    exact LCFSPacketLifetime.invariant_next arrival sample h hFaithful hEpoch hGap

/-- All chronological source histories retain the joint packet-lifetime
agreement, with the explorer continuing through successive busy periods. -/
theorem source_invariants (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    FaithfulArrivals (fun id => BilateralRenewal.anchor gaps (id : ℤ))
      (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1) ∧
    LCFSPacketLifetime.Invariant (BilateralRenewal.anchor gaps)
      ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  induction n with
  | zero =>
    constructor
    · constructor
      · intro packet hp
        change packet ∈ [(0, (0 : ℝ))] at hp
        simp only [List.mem_singleton] at hp
        subst packet
        exact BilateralRenewal.anchor_zero gaps |>.symm
      · intro packet hp
        exact False.elim (List.not_mem_nil hp)
    · exact LCFSPacketLifetime.invariant_initial _
  | succ n ih =>
    have hEpoch := source_next_epoch gaps n
    have hReg := regular_iterate (source_regular gaps hGaps) n
    rw [Function.iterate_succ_apply']
    exact ⟨faithful_next _ _ ih.1 hEpoch, invariant_next _ _ ih.2 ih.1 hEpoch hReg.gap_nonneg⟩

end ButterflyQueues.LCFSContinuingPackets
