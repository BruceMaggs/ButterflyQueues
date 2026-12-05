module
public import ButterflyQueues.LCFSSourceReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSObservationRestart
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSEventIteration
  LCFSChronologicalTrace LCFSContinuingExplorer LCFSContinuingClock LCFSObservationCut

theorem cut_stack_cons (sample : LCFSTermination.Raw) (T : ℝ)
    (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1)
    {r : ℝ≥0} {rest : State} (hStack : sample.1.1.1 = r :: rest) :
    (history sample T).1 = (r - Real.toNNReal (T - sample.1.1.2.1)) :: rest ∧
      Real.toNNReal (T - sample.1.1.2.1) < r := by
  have ht : Queue.threshold sample.1.1 = (r : ℝ) := by
    unfold Queue.threshold LCFSClockRestart.serviceThreshold
    rw [hStack]
    rfl
  have hn := next_clock_le_completion sample (by rw [hStack]; simp)
  rw [ht] at hn
  have hδ : Real.toNNReal (T - sample.1.1.2.1) < r := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hBefore)]
    linarith
  constructor
  · change serve _ sample.1.1.1 = _
    rw [hStack, serve, ite_eq_right (not_le.mpr hδ)]
  · exact hδ

theorem cut_boundary (sample : LCFSTermination.Raw) (hReg : RegularRaw sample)
    (T : ℝ) (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1) :
    Boundary (history sample T).1 := by
  cases hs : sample.1.1.1 with
  | nil => simp [history, hs, serve, Boundary]
  | cons r rest =>
    obtain ⟨hCut, hδ⟩ := cut_stack_cons sample T hBefore hAfter hs
    rw [hCut]
    have hb := hReg.boundary
    rw [hs] at hb
    exact ⟨tsub_le_self.trans hb.1, hb.2⟩

theorem arrival_after_cut (sample : LCFSTermination.Raw) (T : ℝ)
    (hBefore : sample.1.1.2.1 ≤ T) (hGap : 0 ≤ sample.1.1.2.1 + sample.2 - T) :
    Queue.arrive (history sample T, sample.1.1.2.1 + sample.2 - T) = Queue.arrive (sample.1.1, sample.2) := by
  have hg : 0 ≤ sample.2 := by linarith
  apply Prod.ext
  · change (1 :: serve (Real.toNNReal (sample.1.1.2.1 + sample.2 - T))
        (serve (Real.toNNReal (T - sample.1.1.2.1)) sample.1.1.1)) =
      (1 :: serve (Real.toNNReal sample.2) sample.1.1.1)
    rw [serve_add, ← Real.toNNReal_add (sub_nonneg.mpr hBefore) hGap]
    congr 2
    congr 1
    ring
  · change (T + (sample.1.1.2.1 + sample.2 - T),
        (T + (sample.1.1.2.1 + sample.2 - T), true) :: sample.1.1.2.2) =
      (sample.1.1.2.1 + sample.2, (sample.1.1.2.1 + sample.2, true) :: sample.1.1.2.2)
    have ht : T + (sample.1.1.2.1 + sample.2 - T) = sample.1.1.2.1 + sample.2 := by ring
    rw [ht]


theorem completion_after_cut (sample : LCFSTermination.Raw) (T : ℝ)
    (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1)
    (hNonempty : sample.1.1.1 ≠ []) :
    Queue.complete (history sample T) = Queue.complete sample.1.1 := by
  cases hs : sample.1.1.1 with
  | nil => exact False.elim (hNonempty hs)
  | cons r rest =>
    obtain ⟨hCut, hδ⟩ := cut_stack_cons sample T hBefore hAfter hs
    have ht : Queue.threshold sample.1.1 = (r : ℝ) := by
      unfold Queue.threshold LCFSClockRestart.serviceThreshold
      rw [hs]
      rfl
    have hc : Queue.threshold (history sample T) =
        (r : ℝ) - (T - sample.1.1.2.1) := by
      unfold Queue.threshold LCFSClockRestart.serviceThreshold
      rw [hCut]
      change ((r - Real.toNNReal (T - sample.1.1.2.1) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub hδ.le, Real.coe_toNNReal _ (sub_nonneg.mpr hBefore)]
    unfold Queue.complete
    rw [hCut, hs]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [hc, ht]
    change (rest, (T + ((r : ℝ) - (T - sample.1.1.2.1)),
      (T + ((r : ℝ) - (T - sample.1.1.2.1)), false) :: sample.1.1.2.2)) = _
    have hTime : T + ((r : ℝ) - (T - sample.1.1.2.1)) = sample.1.1.2.1 + r := by ring
    rw [hTime]

/-- Continue the real queue from a cut before its next event; the next
boundary history agrees exactly, including the residual stack and records. -/
theorem cut_to_next (sample : LCFSTermination.Raw) (hReg : RegularRaw sample)
    (T : ℝ) (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1) :
    ∃ actions : List Action, Realizes (history sample T) actions (next sample).1.1 := by
  classical
  have hRemain := remaining_gap_positive sample T hAfter
  have hBoundary := cut_boundary sample hReg T hBefore hAfter
  by_cases ha : arrives sample
  · rw [next_arrival ha]
    rw [← arrival_after_cut sample T hBefore hRemain.le]
    cases hs : sample.1.1.1 with
    | nil =>
      exact ⟨_, idle_trace _ (by simp [history, hs, serve]) _ hRemain.le⟩
    | cons r rest =>
      obtain ⟨hCut, hδ⟩ := cut_stack_cons sample T hBefore hAfter hs
      have hNotDone : ¬LCFSTermination.done sample := by
        intro hd
        have he := List.length_eq_zero_iff.mp hd
        rw [hs] at he
        cases he
      have hThreshold : Queue.threshold sample.1.1 = (r : ℝ) := by
        unfold Queue.threshold LCFSClockRestart.serviceThreshold
        rw [hs]
        rfl
      have hSmall := ha.resolve_left hNotDone
      rw [hThreshold] at hSmall
      have hNewThreshold : Queue.threshold (history sample T) =
          (r : ℝ) - (T - sample.1.1.2.1) := by
        unfold Queue.threshold LCFSClockRestart.serviceThreshold
        rw [hCut]
        change ((r - Real.toNNReal (T - sample.1.1.2.1) : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_sub hδ.le, Real.coe_toNNReal _ (sub_nonneg.mpr hBefore)]
      apply arrival_trace _ _ hBoundary hRemain.le (by rw [hNewThreshold]; linarith)
      exact hBoundary.serve_interior (Real.toNNReal_pos.mpr hRemain)
  · rw [next_completion ha]
    rw [← completion_after_cut sample T hBefore hAfter (by
      intro he
      apply ha
      left
      exact List.length_eq_zero_iff.mpr he)]
    apply complete_trace _ hBoundary
    intro he
    cases hs : sample.1.1.1 with
    | nil => exact ha (Or.inl (List.length_eq_zero_iff.mpr hs))
    | cons r rest =>
      rw [(cut_stack_cons sample T hBefore hAfter hs).1] at he
      cases he

/-- From an interior cut, follow any finite number of actual events,
then stop at another arbitrary time before the following event. -/
theorem cut_to_later_cut (sample : LCFSTermination.Raw) (hReg : RegularRaw sample)
    (T : ℝ) (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1)
    (k : ℕ) (S : ℝ)
    (hEndBefore : ((next^[k + 1]) sample).1.1.2.1 ≤ S)
    (hEndAfter : S < (next ((next^[k + 1]) sample)).1.1.2.1) :
    ∃ actions : List Action,
      Realizes (history sample T) actions (history ((next^[k + 1]) sample) S) := by
  obtain ⟨first, hFirst⟩ := cut_to_next sample hReg T hBefore hAfter
  obtain ⟨middle, hMiddle⟩ := LCFSContinuingExplorer.iterate_realizes (next sample) (regular_next hReg) k
  rw [← Function.iterate_succ_apply] at hMiddle
  have hLast := partial_realizes ((next^[k + 1]) sample) (regular_iterate hReg (k + 1)) S hEndBefore hEndAfter
  exact ⟨first ++ middle ++ [.service (Real.toNNReal (S - ((next^[k + 1]) sample).1.1.2.1))],
    (hFirst.append hMiddle).append hLast⟩
end ButterflyQueues.LCFSObservationRestart