module
public import ButterflyQueues.LCFSContinuingExplorer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSContinuingClock
open LCFSResidualStack LCFSEventIteration LCFSChronologicalTrace LCFSContinuingExplorer BilateralRenewal

def arrives (sample : LCFSTermination.Raw) : Prop :=
  LCFSTermination.done sample ∨ sample.2 < Queue.threshold sample.1.1

theorem next_arrival {sample : LCFSTermination.Raw} (h : arrives sample) :
    next sample = ((Queue.arrive (sample.1.1, sample.2), fun k => sample.1.2 (k + 1)), sample.1.2 0) := by
  by_cases hd : LCFSTermination.done sample
  · exact idle_next hd
  · have ha := h.resolve_left hd
    rw [next_eq_busy hd]
    simp only [LCFSTermination.next, ite_eq_right hd, ite_eq_left ha, eventMap, ite_true,
      arrivalStep, swapLast, Function.comp_apply]

theorem next_completion {sample : LCFSTermination.Raw} (h : ¬arrives sample) :
    next sample = ((Queue.complete sample.1.1, sample.1.2), sample.2 - Queue.threshold sample.1.1) := by
  have hd : ¬LCFSTermination.done sample := fun hd => h (Or.inl hd)
  have ha : ¬sample.2 < Queue.threshold sample.1.1 := fun ha => h (Or.inr ha)
  rw [next_eq_busy hd]
  simp only [LCFSTermination.next, ite_eq_right hd, ite_eq_right ha, eventMap,
    Bool.false_eq_true, ite_false, completeStep]

abbrev Tracked := LCFSTermination.Raw × ℕ

def trackedNext (tracked : Tracked) : Tracked := by
  classical
  exact if arrives tracked.1 then (next tracked.1, tracked.2 + 1) else (next tracked.1, tracked.2)

theorem trackedNext_fst (tracked : Tracked) : (trackedNext tracked).1 = next tracked.1 := by
  unfold trackedNext
  split_ifs <;> rfl

theorem tracked_iterate_fst (sample : LCFSTermination.Raw) (count n : ℕ) :
    ((trackedNext^[n]) (sample, count)).1 = (next^[n]) sample := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', trackedNext_fst, ih]

/-- Exact source identities retained through both busy and idle events. -/
structure SourceClock (gaps : Gaps) (tracked : Tracked) : Prop where
  one_le : 1 ≤ tracked.2
  next_epoch : tracked.1.1.1.2.1 + tracked.1.2 = anchor gaps (tracked.2 : ℤ)
  future_tail : ∀ k, tracked.1.1.2 k = (gaps ((tracked.2 : ℤ) + k) : ℝ)
  last_epoch : anchor gaps ((tracked.2 : ℤ) - 1) ≤ tracked.1.1.1.2.1

theorem source_clock_initial (gaps : Gaps) : SourceClock gaps (LCFSTermination.sourceSample gaps, 1) := by
  constructor
  · exact le_rfl
  · change 0 + (gaps 0 : ℝ) = anchor gaps 1
    simpa only [anchor_zero, zero_add] using (anchor_succ gaps 0).symm
  · intro k
    change (gaps ((k : ℤ) + 1) : ℝ) = (gaps (1 + (k : ℤ)) : ℝ)
    rw [add_comm]
  · simp [LCFSTermination.sourceSample, Queue.initial, anchor_zero]

theorem SourceClock.advance {gaps : Gaps} {tracked : Tracked} (h : SourceClock gaps tracked) :
    SourceClock gaps (trackedNext tracked) := by
  classical
  rcases tracked with ⟨sample, count⟩
  by_cases ha : arrives sample
  · rw [trackedNext, ite_eq_left ha, next_arrival ha]
    constructor
    · exact Nat.le_succ_of_le h.one_le
    · change (sample.1.1.2.1 + sample.2) + sample.1.2 0 = anchor gaps ((count + 1 : ℕ) : ℤ)
      rw [h.next_epoch, h.future_tail 0]
      simpa only [Prod.snd, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one] using (anchor_succ gaps (count : ℤ)).symm
    · intro k
      change sample.1.2 (k + 1) = (gaps (((count + 1 : ℕ) : ℤ) + k) : ℝ)
      rw [h.future_tail]
      congr 2
      simp only [Nat.cast_add, Nat.cast_one]
      omega
    · change anchor gaps (((count + 1 : ℕ) : ℤ) - 1) ≤ sample.1.1.2.1 + sample.2
      rw [h.next_epoch]
      have hIndex : ((count + 1 : ℕ) : ℤ) - 1 = (count : ℤ) := by omega
      rw [hIndex]
  · rw [trackedNext, ite_eq_right ha, next_completion ha]
    constructor
    · exact h.one_le
    · change sample.1.1.2.1 + Queue.threshold sample.1.1 + (sample.2 - Queue.threshold sample.1.1) = _
      linarith [h.next_epoch]
    · exact h.future_tail
    · change anchor gaps ((count : ℤ) - 1) ≤ sample.1.1.2.1 + Queue.threshold sample.1.1
      exact h.last_epoch.trans (le_add_of_nonneg_right (LCFSClockRestart.serviceThreshold_nonneg _))

theorem source_clock_iterate (gaps : Gaps) (n : ℕ) :
    SourceClock gaps ((trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)) := by
  induction n with
  | zero => exact source_clock_initial gaps
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.advance


theorem next_arrival_length {sample : LCFSTermination.Raw} (h : RegularRaw sample) (ha : arrives sample) :
    (next sample).1.1.1.length = sample.1.1.1.length + 1 := by
  rw [next_arrival ha]
  change (1 :: serve (Real.toNNReal sample.2) sample.1.1.1).length = sample.1.1.1.length + 1
  cases hStack : sample.1.1.1 with
  | nil => rfl
  | cons r rest =>
    have hd : ¬LCFSTermination.done sample := by
      intro hd
      have hn := List.length_eq_zero_iff.mp hd
      rw [hStack] at hn
      cases hn
    have hBefore := ha.resolve_left hd
    have hThreshold : Queue.threshold sample.1.1 = (r : ℝ) := by
      unfold Queue.threshold LCFSClockRestart.serviceThreshold
      rw [hStack]
      rfl
    rw [hThreshold] at hBefore
    have hLt : Real.toNNReal sample.2 < r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ h.gap_nonneg]
      exact hBefore
    rw [serve, ite_eq_right (not_le.mpr hLt)]
    rfl

theorem next_completion_length {sample : LCFSTermination.Raw} (ha : ¬arrives sample) :
    (next sample).1.1.1.length + 1 = sample.1.1.1.length := by
  have hd : ¬LCFSTermination.done sample := fun hd => ha (Or.inl hd)
  have hPos : 0 < sample.1.1.1.length := Nat.pos_of_ne_zero hd
  rw [next_completion ha]
  change (sample.1.1.1.drop 1).length + 1 = sample.1.1.1.length
  rw [List.length_drop]
  omega

/-- Every event is either a unit-job arrival or a completion; this
balance prevents infinitely many completions before finitely many arrivals. -/
theorem source_balance (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    n + ((trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)).1.1.1.1.length + 1 =
      2 * ((trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let current := (trackedNext^[n]) (LCFSTermination.sourceSample gaps, 1)
    have hReg : RegularRaw current.1 := by
      dsimp [current]
      rw [tracked_iterate_fst]
      exact regular_iterate (source_regular gaps hGaps) n
    change n + current.1.1.1.1.length + 1 = 2 * current.2 at ih
    rw [Function.iterate_succ_apply']
    change n + 1 + (trackedNext current).1.1.1.1.length + 1 = 2 * (trackedNext current).2
    classical
    by_cases ha : arrives current.1
    · have hLen := next_arrival_length hReg ha
      rw [trackedNext, ite_eq_left ha]
      change n + 1 + (next current.1).1.1.1.length + 1 = 2 * (current.2 + 1)
      omega
    · have hLen := next_completion_length ha
      rw [trackedNext, ite_eq_right ha]
      change n + 1 + (next current.1).1.1.1.length + 1 = 2 * current.2
      omega

/-- The explorer reaches the Nth source epoch after at most 2N+1 events. -/
theorem source_clock_lower_bound (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (N : ℕ) :
    anchor gaps (N : ℤ) ≤ ((next^[2 * N + 1]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  let current := (trackedNext^[2 * N + 1]) (LCFSTermination.sourceSample gaps, 1)
  have hClock : SourceClock gaps current := source_clock_iterate gaps (2 * N + 1)
  have hBalance : 2 * N + 1 + current.1.1.1.1.length + 1 = 2 * current.2 := source_balance gaps hGaps _
  have hIndex : (N : ℤ) ≤ (current.2 : ℤ) - 1 := by omega
  have hLower := (anchor_monotone gaps hIndex).trans hClock.last_epoch
  have hFst : current.1 = (next^[2 * N + 1]) (LCFSTermination.sourceSample gaps) :=
    tracked_iterate_fst _ 1 (2 * N + 1)
  rwa [hFst] at hLower

/-- Divergent source epochs imply the actual continuing event clock
passes every finite observation time after finitely many events. -/
theorem source_covers_time (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop) (T : ℝ) :
    ∃ n : ℕ, T ≤ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  obtain ⟨N, hN⟩ := ((Filter.tendsto_atTop.1 hFuture) T).exists
  exact ⟨2 * N + 1, hN.trans (source_clock_lower_bound gaps hGaps N)⟩

/-- Finite actual regular event traces cover every bounded time horizon;
this is the required non-explosion statement for later trace cuts. -/
theorem finite_horizon_trace (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop) (T : ℝ) :
    ∃ n : ℕ, ∃ actions : List LCFSStackReversal.Action,
      Realizes emptyHistory actions ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1 ∧
      T ≤ ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := by
  obtain ⟨n, hn⟩ := source_covers_time gaps hGaps hFuture T
  obtain ⟨actions, hActions⟩ := LCFSContinuingExplorer.source_history_realizes gaps hGaps n
  exact ⟨n, actions, hActions, hn⟩
end ButterflyQueues.LCFSContinuingClock
