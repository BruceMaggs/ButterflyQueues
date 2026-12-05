module
public import ButterflyQueues.LCFSObservationCut
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSObservationDepartures
open LCFSEventIteration LCFSContinuingExplorer LCFSContinuingClock BilateralRenewal
open LCFSFiniteReconstruction LCFSChronologicalDepartures

theorem counting_restrict_of_le (events : List ℝ) (T : ℝ) (h : ∀ t ∈ events, t ≤ T) :
    (FiniteCounting.counting events).restrict (Iic T) = FiniteCounting.counting events := by
  induction events with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons t rest ih =>
    rw [LCFSChildRelabel.counting_cons, Measure.restrict_add,
      restrict_dirac' measurableSet_Iic]
    simp only [mem_Iic, h t (by simp), ite_true]
    rw [ih (fun s hs => h s (by simp [hs]))]

theorem next_records_restrict (sample : LCFSTermination.Raw) (T : ℝ)
    (hAfter : T < (next sample).1.1.2.1)
    (hOld : ∀ t ∈ observedDepartures sample.1.1.2.2, t ≤ T) :
    (FiniteCounting.counting (observedDepartures (next sample).1.1.2.2)).restrict (Iic T) =
      FiniteCounting.counting (observedDepartures sample.1.1.2.2) := by
  classical
  by_cases ha : arrives sample
  · rw [next_arrival ha]
    exact counting_restrict_of_le _ T hOld
  · rw [next_completion ha] at hAfter ⊢
    change (FiniteCounting.counting ((sample.1.1.2.1 + Queue.threshold sample.1.1) ::
      observedDepartures sample.1.1.2.2)).restrict (Iic T) = _
    rw [LCFSChildRelabel.counting_cons, Measure.restrict_add,
      restrict_dirac' measurableSet_Iic]
    change T < sample.1.1.2.1 + Queue.threshold sample.1.1 at hAfter
    simp only [mem_Iic, not_le.mpr hAfter, ite_false, zero_add]
    exact counting_restrict_of_le _ T hOld

/-- Exact source departure measure at every real observation cut, rather
than only at event clocks. No departures are lost at a tied boundary. -/
theorem recorded_eq_source_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1) :
    FiniteCounting.counting (observedDepartures
      (LCFSObservationCut.history ((next^[n]) (LCFSTermination.sourceSample gaps)) T).2.2) =
      (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc 0 T) := by
  let sample := (next^[n]) (LCFSTermination.sourceSample gaps)
  have hNext := LCFSEmptyRoot.recorded_eq_source gaps hGaps hStable hEmpty hClears (n + 1)
  rw [Function.iterate_succ_apply'] at hNext
  have hRestrict := congrArg (fun μ : Measure ℝ => μ.restrict (Iic T)) hNext
  have hInter : Iic T ∩ Ioc 0 (next sample).1.1.2.1 = Ioc 0 T := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · tauto
    · intro ht; exact ⟨ht.2, ht.1, ht.2.trans hAfter.le⟩
  rw [Measure.restrict_restrict measurableSet_Iic, hInter] at hRestrict
  have hOld : ∀ t ∈ observedDepartures sample.1.1.2.2, t ≤ T := by
    intro t ht
    obtain ⟨event, he, hEq⟩ := LCFSContinuingRecords.observed_departure_mem ht
    rw [← hEq]
    exact (LCFSContinuingRecords.history_events_bounded gaps hGaps n event he).trans hBefore
  exact (next_records_restrict sample T hAfter hOld).symm.trans hRestrict

/-- Finite regular dynamics and the actual source departure measure
agree at an arbitrary prescribed nonnegative time. -/
theorem source_cut_trace (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ n : ℕ, ∃ actions : List LCFSStackReversal.Action,
      LCFSChronologicalTrace.Realizes LCFSChronologicalTrace.emptyHistory actions
        (LCFSObservationCut.history ((next^[n]) (LCFSTermination.sourceSample gaps)) T) ∧
      (LCFSStackReversal.elapsed actions : ℝ) = T ∧
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe 0 actions)) =
        (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc 0 T) := by
  obtain ⟨n, actions, hActions, hBefore, hAfter⟩ :=
    LCFSObservationCut.source_cut_realizes gaps hGaps hFuture T hT
  refine ⟨n, actions, hActions, ?_, ?_⟩
  · have hc := hActions.clock_eq
    change T = 0 + (LCFSStackReversal.elapsed actions : ℝ) at hc
    simpa only [zero_add] using hc.symm
  · have he := hActions.events_eq
    change (LCFSObservationCut.history ((next^[n]) (LCFSTermination.sourceSample gaps)) T).2.2 =
      (LCFSTimedReversal.observe 0 actions).reverse ++ [] at he
    rw [List.append_nil] at he
    rw [← observed_reverse, ← he]
    exact recorded_eq_source_cut gaps hGaps hStable hEmpty hClears n T hBefore hAfter
end ButterflyQueues.LCFSObservationDepartures