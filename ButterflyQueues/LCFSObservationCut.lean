module
public import ButterflyQueues.LCFSEmptyRoot

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSObservationCut
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSEventIteration
  LCFSChronologicalTrace LCFSContinuingExplorer LCFSContinuingClock BilateralRenewal

theorem next_clock_le_arrival (sample : LCFSTermination.Raw) :
    (next sample).1.1.2.1 ≤ sample.1.1.2.1 + sample.2 := by
  classical
  by_cases ha : arrives sample
  · rw [next_arrival ha]
    exact le_rfl
  · rw [next_completion ha]
    change sample.1.1.2.1 + Queue.threshold sample.1.1 ≤ _
    exact add_le_add le_rfl (le_of_not_gt (fun h => ha (Or.inr h)))

theorem next_clock_le_completion (sample : LCFSTermination.Raw) (hNonempty : sample.1.1.1 ≠ []) :
    (next sample).1.1.2.1 ≤ sample.1.1.2.1 + Queue.threshold sample.1.1 := by
  classical
  by_cases ha : arrives sample
  · have hd : ¬LCFSTermination.done sample := fun hd => hNonempty (List.length_eq_zero_iff.mp hd)
    rw [next_arrival ha]
    change sample.1.1.2.1 + sample.2 ≤ _
    exact add_le_add le_rfl (ha.resolve_left hd).le
  · rw [next_completion ha]
    exact le_rfl

theorem next_clock_mono (sample : LCFSTermination.Raw) (h : RegularRaw sample) :
    sample.1.1.2.1 ≤ (next sample).1.1.2.1 := by
  classical
  by_cases ha : arrives sample
  · rw [next_arrival ha]
    exact le_add_of_nonneg_right h.gap_nonneg
  · rw [next_completion ha]
    exact le_add_of_nonneg_right (LCFSClockRestart.serviceThreshold_nonneg _)

/-- Select the last event at or before T, so ties at T are completely
processed before the cut; the next event lies strictly after T. -/
theorem exists_straddling (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ n : ℕ, ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T ∧
      T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1 := by
  obtain ⟨N, hN⟩ := source_covers_time gaps hGaps hFuture (T + 1)
  have hExists : ∃ n : ℕ, T < ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := ⟨N, by linarith⟩
  let m := Nat.find hExists
  have hAfter : T < ((next^[m]) (LCFSTermination.sourceSample gaps)).1.1.2.1 := Nat.find_spec hExists
  have hmPos : 0 < m := by
    by_contra h
    have hm : m = 0 := by omega
    rw [hm] at hAfter
    change T < 0 at hAfter
    exact (not_lt_of_ge hT) hAfter
  refine ⟨m - 1, le_of_not_gt (Nat.find_min hExists (by omega)), ?_⟩
  have hm : m - 1 + 1 = m := by omega
  rw [← hm, Function.iterate_succ_apply'] at hAfter
  exact hAfter

def history (sample : LCFSTermination.Raw) (T : ℝ) : Queue.History :=
  (serve (Real.toNNReal (T - sample.1.1.2.1)) sample.1.1.1, T, sample.1.1.2.2)

/-- Before the next event, service advances the actual history exactly
to T without introducing a completion or an arrival. -/
theorem partial_realizes (sample : LCFSTermination.Raw) (hReg : RegularRaw sample) (T : ℝ)
    (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1) :
    Realizes sample.1.1 [.service (Real.toNNReal (T - sample.1.1.2.1))] (history sample T) := by
  let δ := Real.toNNReal (T - sample.1.1.2.1)
  have hδ : (δ : ℝ) = T - sample.1.1.2.1 := Real.coe_toNNReal _ (sub_nonneg.mpr hBefore)
  constructor
  · change REvolution sample.1.1.1 [.service δ] (serve δ sample.1.1.1)
    cases hStack : sample.1.1.1 with
    | nil => exact REvolution.cons (RStep.service (RFlow.idle δ)) (REvolution.nil [])
    | cons r rest =>
      have hNonempty : sample.1.1.1 ≠ [] := by rw [hStack]; simp
      have hNext := next_clock_le_completion sample hNonempty
      have hThreshold : Queue.threshold sample.1.1 = (r : ℝ) := by
        unfold Queue.threshold LCFSClockRestart.serviceThreshold
        rw [hStack]
        rfl
      rw [hThreshold] at hNext
      have hLt : δ < r := by rw [← NNReal.coe_lt_coe, hδ]; linarith
      have hBoundary := hReg.boundary
      rw [hStack] at hBoundary
      have hEq : δ + (r - δ) = r := add_tsub_cancel_of_le hLt.le
      have hFlow : RFlow δ (r :: rest) ((r - δ) :: rest) := by
        simpa only [hEq] using RFlow.busy δ (r - δ) rest (by rw [hEq]; exact hBoundary.1) hBoundary.2
      rw [serve, ite_eq_right (not_le.mpr hLt)]
      exact REvolution.cons (RStep.service hFlow) (REvolution.nil _)
  · change T = sample.1.1.2.1 + (elapsed [.service δ] : ℝ)
    simp only [elapsed_cons, Action.duration, elapsed_nil, add_zero]
    rw [hδ]
    ring
  · simp [history, LCFSTimedReversal.observe, LCFSTimedReversal.emissions]

theorem remaining_gap_positive (sample : LCFSTermination.Raw) (T : ℝ)
    (hAfter : T < (next sample).1.1.2.1) : 0 < sample.1.1.2.1 + sample.2 - T := by
  have hBound := next_clock_le_arrival sample
  linarith

/-- An actual finite regular trace reaches every exact observation time,
including all boundary events tied at that time. -/
theorem source_cut_realizes (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ n : ℕ, ∃ actions : List Action,
      Realizes emptyHistory actions (history ((next^[n]) (LCFSTermination.sourceSample gaps)) T) ∧
      ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T ∧
      T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1 := by
  obtain ⟨n, hBefore, hAfter⟩ := exists_straddling gaps hGaps hFuture T hT
  obtain ⟨actions, hActions⟩ := LCFSContinuingExplorer.source_history_realizes gaps hGaps n
  exact ⟨n, actions ++ [.service (Real.toNNReal (T - ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1))],
    hActions.append (partial_realizes _ (regular_iterate (source_regular gaps hGaps) n) T hBefore hAfter), hBefore, hAfter⟩

end ButterflyQueues.LCFSObservationCut
