module
public import ButterflyQueues.LCFSReconstructionReset
public import ButterflyQueues.LCFSPacketLifetime

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChronologicalTrace
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSEventIteration

/-- A primitive trace realizes an actual chronological queue history,
including its residual stack, clock and all recorded boundary events. -/
structure Realizes (before : Queue.History) (actions : List Action) (after : Queue.History) : Prop where
  dynamics : REvolution before.1 actions after.1
  clock_eq : after.2.1 = before.2.1 + (elapsed actions : ℝ)
  events_eq : after.2.2 = (LCFSTimedReversal.observe before.2.1 actions).reverse ++ before.2.2

theorem Realizes.refl (history : Queue.History) : Realizes history [] history :=
  ⟨REvolution.nil _, by simp, by simp [LCFSTimedReversal.observe]⟩

theorem Realizes.append {a b c : Queue.History} {first second : List Action}
    (hFirst : Realizes a first b) (hSecond : Realizes b second c) : Realizes a (first ++ second) c := by
  constructor
  · exact hFirst.dynamics.append hSecond.dynamics
  · rw [hSecond.clock_eq, hFirst.clock_eq, elapsed_append, NNReal.coe_add, add_assoc]
  · rw [LCFSTimedReversal.observe_append, List.reverse_append, hSecond.events_eq,
      hFirst.events_eq, hFirst.clock_eq, List.append_assoc]

theorem complete_trace (history : Queue.History) (hBoundary : Boundary history.1) (hNonempty : history.1 ≠ []) :
    ∃ actions : List Action, Realizes history actions (Queue.complete history) := by
  rcases history with ⟨stack, time, events⟩
  cases stack with
  | nil => exact False.elim (hNonempty rfl)
  | cons r rest =>
    refine ⟨[.service r, .departure], ?_⟩
    have hFlow : RFlow r (r :: rest) (0 :: rest) := by
      simpa only [add_zero] using RFlow.busy r 0 rest (by simpa only [add_zero] using hBoundary.1) hBoundary.2
    constructor
    · exact REvolution.cons (RStep.service hFlow) (REvolution.cons (RStep.departure rest hBoundary.2) (REvolution.nil rest))
    · change time + (r : ℝ) = time + (elapsed [.service r, .departure] : ℝ)
      simp [elapsed, Action.duration]
    · change (time + (r : ℝ), false) :: events =
        (LCFSTimedReversal.observe time [.service r, .departure]).reverse ++ events
      simp [LCFSTimedReversal.observe, LCFSTimedReversal.emissions, Action.duration]

theorem arrival_trace (history : Queue.History) (gap : ℝ) (hBoundary : Boundary history.1)
    (hGap : 0 ≤ gap) (hBefore : gap < Queue.threshold history)
    (hInterior : Interior (serve (Real.toNNReal gap) history.1)) :
    ∃ actions : List Action, Realizes history actions (Queue.arrive (history, gap)) := by
  rcases history with ⟨stack, time, events⟩
  cases stack with
  | nil =>
    have hThreshold : Queue.threshold ([], time, events) = 0 := rfl
    rw [hThreshold] at hBefore
    exact False.elim ((not_lt_of_ge hGap) hBefore)
  | cons r rest =>
    have hLt : Real.toNNReal gap < r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hGap]
      exact hBefore
    have hEq : Real.toNNReal gap + (r - Real.toNNReal gap) = r := add_tsub_cancel_of_le hLt.le
    have hServed : serve (Real.toNNReal gap) (r :: rest) = (r - Real.toNNReal gap) :: rest := by
      rw [serve, ite_eq_right (not_le.mpr hLt)]
    rw [hServed] at hInterior
    have hFlow : RFlow (Real.toNNReal gap) (r :: rest) ((r - Real.toNNReal gap) :: rest) := by
      simpa only [hEq] using RFlow.busy (Real.toNNReal gap) (r - Real.toNNReal gap) rest
        (by rw [hEq]; exact hBoundary.1) hBoundary.2
    refine ⟨[.service (Real.toNNReal gap), .arrival], ?_⟩
    constructor
    · change REvolution _ _ (1 :: serve (Real.toNNReal gap) (r :: rest))
      rw [hServed]
      exact REvolution.cons (RStep.service hFlow) (REvolution.cons (RStep.arrival _ hInterior) (REvolution.nil _))
    · simp [Queue.arrive, elapsed, Action.duration, Real.coe_toNNReal _ hGap]
    · simp [Queue.arrive, LCFSTimedReversal.observe, LCFSTimedReversal.emissions,
        Action.duration, Real.coe_toNNReal _ hGap]


/-- Regularity of the actual residual stack and unrevealed input clocks.
A zero residual arrival gap is allowed only after an interior stack cut. -/
structure RegularRaw (sample : LCFSTermination.Raw) : Prop where
  boundary : Boundary sample.1.1.1
  gap_nonneg : 0 ≤ sample.2
  zero_interior : sample.2 = 0 → Interior sample.1.1.1
  tail_positive : ∀ k, 0 < sample.1.2 k

theorem RegularRaw.ready {sample : LCFSTermination.Raw} (h : RegularRaw sample) :
    Interior (serve (Real.toNNReal sample.2) sample.1.1.1) := by
  by_cases hZero : sample.2 = 0
  · exact (h.zero_interior hZero).serve _
  · exact h.boundary.serve_interior (Real.toNNReal_pos.mpr (lt_of_le_of_ne h.gap_nonneg (Ne.symm hZero)))

theorem Boundary.tail_interior {stack : State} (h : Boundary stack) : Interior (stack.drop 1) := by
  cases stack with
  | nil => simp [Interior]
  | cons r rest => exact h.2

theorem RegularRaw.next {sample : LCFSTermination.Raw} (h : RegularRaw sample) :
    RegularRaw (LCFSTermination.next sample) := by
  by_cases hDone : LCFSTermination.done sample
  · simpa only [LCFSTermination.next, ite_eq_left hDone] using h
  · by_cases hArrival : sample.2 < Queue.threshold sample.1.1
    · have hNext : LCFSTermination.next sample =
          ((Queue.arrive (sample.1.1, sample.2), fun k => sample.1.2 (k + 1)), sample.1.2 0) := by
        simp only [LCFSTermination.next, ite_eq_right hDone, ite_eq_left hArrival,
          eventMap, ite_true, arrivalStep, swapLast, Function.comp_apply]
      rw [hNext]
      constructor
      · exact ⟨le_rfl, h.ready⟩
      · exact (h.tail_positive 0).le
      · intro hZero
        exact False.elim ((h.tail_positive 0).ne' hZero)
      · intro k
        exact h.tail_positive (k + 1)
    · have hNext : LCFSTermination.next sample =
          ((Queue.complete sample.1.1, sample.1.2), sample.2 - Queue.threshold sample.1.1) := by
        simp only [LCFSTermination.next, ite_eq_right hDone, ite_eq_right hArrival,
          eventMap, Bool.false_eq_true, ite_false, completeStep]
      rw [hNext]
      constructor
      · exact (Boundary.tail_interior h.boundary).boundary
      · exact sub_nonneg.mpr (le_of_not_gt hArrival)
      · intro _
        exact (Boundary.tail_interior h.boundary)
      · exact h.tail_positive

/-- Each genuine chronological event has a regular primitive trace with
exactly the same clock update and retained event history. -/
theorem next_realizes (sample : LCFSTermination.Raw) (h : RegularRaw sample) :
    ∃ actions : List Action, Realizes sample.1.1 actions (LCFSTermination.next sample).1.1 := by
  by_cases hDone : LCFSTermination.done sample
  · rw [LCFSTermination.next, ite_eq_left hDone]
    exact ⟨[], Realizes.refl _⟩
  · by_cases hArrival : sample.2 < Queue.threshold sample.1.1
    · have hNext : (LCFSTermination.next sample).1.1 = Queue.arrive (sample.1.1, sample.2) := by
        simp only [LCFSTermination.next, ite_eq_right hDone, ite_eq_left hArrival,
          eventMap, ite_true, arrivalStep, swapLast, Function.comp_apply]
      rw [hNext]
      exact arrival_trace _ _ h.boundary h.gap_nonneg hArrival h.ready
    · have hNext : (LCFSTermination.next sample).1.1 = Queue.complete sample.1.1 := by
        simp only [LCFSTermination.next, ite_eq_right hDone, ite_eq_right hArrival,
          eventMap, Bool.false_eq_true, ite_false, completeStep]
      rw [hNext]
      apply complete_trace _ h.boundary
      intro hEmpty
      apply hDone
      change sample.1.1.1.length = 0
      rw [hEmpty]
      rfl

theorem RegularRaw.iterate {sample : LCFSTermination.Raw} (h : RegularRaw sample) (n : ℕ) :
    RegularRaw ((LCFSTermination.next^[n]) sample) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

theorem iterate_realizes (sample : LCFSTermination.Raw) (h : RegularRaw sample) (n : ℕ) :
    ∃ actions : List Action, Realizes sample.1.1 actions ((LCFSTermination.next^[n]) sample).1.1 := by
  induction n with
  | zero => exact ⟨[], Realizes.refl _⟩
  | succ n ih =>
    obtain ⟨first, hFirst⟩ := ih
    obtain ⟨second, hSecond⟩ := next_realizes _ (h.iterate n)
    rw [Function.iterate_succ_apply']
    exact ⟨first ++ second, hFirst.append hSecond⟩

def emptyHistory : Queue.History := ([], 0, [])

theorem initial_realizes : Realizes emptyHistory [.arrival] Queue.initial := by
  constructor
  · exact REvolution.cons (RStep.arrival [] (by simp [Interior])) (REvolution.nil [1])
  · simp [emptyHistory, Queue.initial, elapsed, Action.duration]
  · simp [emptyHistory, Queue.initial, LCFSTimedReversal.observe, LCFSTimedReversal.emissions]

theorem source_regular (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) :
    RegularRaw (LCFSTermination.sourceSample gaps) where
  boundary := ⟨le_rfl, by simp [Interior]⟩
  gap_nonneg := (hGaps 0).le
  zero_interior hZero := False.elim ((hGaps 0).ne' hZero)
  tail_positive k := hGaps ((k : ℤ) + 1)

/-- Actual source-driven histories, not abstract candidate trajectories,
are realized by regular work-conserving traces from the empty queue. -/
theorem source_history_realizes (gaps : BilateralRenewal.Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ)) (n : ℕ) :
    ∃ actions : List Action, Realizes emptyHistory actions
      ((LCFSTermination.next^[n]) (LCFSTermination.sourceSample gaps)).1.1 := by
  obtain ⟨actions, hActions⟩ := iterate_realizes _ (source_regular gaps hGaps) n
  exact ⟨.arrival :: actions, initial_realizes.append hActions⟩
end ButterflyQueues.LCFSChronologicalTrace
