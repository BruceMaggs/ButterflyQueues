module
public import ButterflyQueues.LCFSChronologicalDepartures

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSContinuingExplorer
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSEventIteration LCFSChronologicalTrace

/-- The chronological explorer continues through idle periods: after an
empty reset it waits for the next input and starts the next busy period. -/
def next (sample : LCFSTermination.Raw) : LCFSTermination.Raw := by
  classical
  exact if LCFSTermination.done sample then
    eventMap Queue.threshold Queue.complete Queue.arrive true sample
  else LCFSTermination.next sample

theorem next_eq_busy {sample : LCFSTermination.Raw} (h : ¬LCFSTermination.done sample) :
    next sample = LCFSTermination.next sample := by rw [next, ite_eq_right h]

theorem idle_next {sample : LCFSTermination.Raw} (h : LCFSTermination.done sample) :
    next sample = ((Queue.arrive (sample.1.1, sample.2), fun k => sample.1.2 (k + 1)), sample.1.2 0) := by
  simp only [next, ite_eq_left h, eventMap, ite_true, arrivalStep, swapLast, Function.comp_apply]

theorem regular_next {sample : LCFSTermination.Raw} (h : RegularRaw sample) : RegularRaw (next sample) := by
  by_cases hd : LCFSTermination.done sample
  · have hEmpty : sample.1.1.1 = [] := List.length_eq_zero_iff.mp hd
    rw [idle_next hd]
    constructor
    · change Boundary (1 :: serve (Real.toNNReal sample.2) sample.1.1.1)
      rw [hEmpty]
      exact ⟨le_rfl, by simp [serve, Interior]⟩
    · exact (h.tail_positive 0).le
    · intro hZero
      exact False.elim ((h.tail_positive 0).ne' hZero)
    · exact fun k => h.tail_positive (k + 1)
  · rw [next_eq_busy hd]
    exact h.next

theorem idle_trace (history : Queue.History) (hEmpty : history.1 = []) (gap : ℝ) (hGap : 0 ≤ gap) :
    Realizes history [.service (Real.toNNReal gap), .arrival] (Queue.arrive (history, gap)) := by
  constructor
  · change REvolution history.1 _ (1 :: serve (Real.toNNReal gap) history.1)
    rw [hEmpty]
    exact REvolution.cons (RStep.service (RFlow.idle _))
      (REvolution.cons (RStep.arrival [] (by simp [Interior])) (REvolution.nil [1]))
  · simp [Queue.arrive, elapsed, Action.duration, Real.coe_toNNReal _ hGap]
  · simp [Queue.arrive, LCFSTimedReversal.observe, LCFSTimedReversal.emissions,
      Action.duration, Real.coe_toNNReal _ hGap]

theorem next_realizes (sample : LCFSTermination.Raw) (h : RegularRaw sample) :
    ∃ actions : List Action, Realizes sample.1.1 actions (next sample).1.1 := by
  by_cases hd : LCFSTermination.done sample
  · rw [idle_next hd]
    exact ⟨[.service (Real.toNNReal sample.2), .arrival],
      idle_trace _ (List.length_eq_zero_iff.mp hd) _ h.gap_nonneg⟩
  · rw [next_eq_busy hd]
    exact LCFSChronologicalTrace.next_realizes sample h

theorem regular_iterate {sample : LCFSTermination.Raw} (h : RegularRaw sample) (n : ℕ) :
    RegularRaw ((next^[n]) sample) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact regular_next ih

theorem iterate_realizes (sample : LCFSTermination.Raw) (h : RegularRaw sample) (n : ℕ) :
    ∃ actions : List Action, Realizes sample.1.1 actions ((next^[n]) sample).1.1 := by
  induction n with
  | zero => exact ⟨[], Realizes.refl _⟩
  | succ n ih =>
    obtain ⟨first, hFirst⟩ := ih
    obtain ⟨second, hSecond⟩ := next_realizes _ (regular_iterate h n)
    rw [Function.iterate_succ_apply']
    exact ⟨first ++ second, hFirst.append hSecond⟩

/-- The same concrete source-driven trace construction now covers all
successive busy periods, rather than stopping at the first empty state. -/
theorem source_history_realizes (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    ∃ actions : List Action, Realizes emptyHistory actions
      ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  obtain ⟨actions, hActions⟩ := iterate_realizes _ (source_regular gaps hGaps) n
  exact ⟨.arrival :: actions, initial_realizes.append hActions⟩

/-- Before the first empty state the continuing explorer is exactly the
already certified stopped explorer, including its original lifetime records. -/
theorem iterate_eq_until_return (sample : LCFSTermination.Raw)
    (hTerminates : ∃ n, LCFSTermination.done ((LCFSTermination.next^[n]) sample))
    (n : ℕ) (hn : n ≤ LCFSTermination.returnIndex sample) :
    (next^[n]) sample = (LCFSTermination.next^[n]) sample := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih (by omega)]
    exact next_eq_busy ((LCFSTermination.returnIndex_spec hTerminates).2 n (by omega))

end ButterflyQueues.LCFSContinuingExplorer
