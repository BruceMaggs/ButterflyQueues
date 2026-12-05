module
public import ButterflyQueues.LCFSEventResets
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSResetWindows
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSChronologicalTrace
  LCFSContinuingExplorer LCFSContinuingClock LCFSObservationCut LCFSObservationRestart
  LCFSWindowRecords LCFSFiniteReconstruction BilateralRenewal

theorem cut_to_later_event_strict (sample : LCFSTermination.Raw) (hReg : RegularRaw sample)
    (T : ℝ) (hBefore : sample.1.1.2.1 ≤ T) (hAfter : T < (next sample).1.1.2.1) (k : ℕ) :
    ∃ actions : List Action, Realizes (history sample T) actions ((next^[k + 1]) sample).1.1 ∧
      ∀ event ∈ LCFSTimedReversal.observe T actions, T < event.1 := by
  obtain ⟨first, hFirst, hStrict⟩ := cut_to_next_strict sample hReg T hBefore hAfter
  obtain ⟨middle, hMiddle⟩ := LCFSContinuingExplorer.iterate_realizes (next sample) (regular_next hReg) k
  rw [← Function.iterate_succ_apply] at hMiddle
  refine ⟨first ++ middle, hFirst.append hMiddle, ?_⟩
  intro event he
  rw [LCFSTimedReversal.observe_append] at he
  rcases List.mem_append.mp he with hf | hm
  · exact hStrict event hf
  · have hc := hFirst.clock_eq
    change (next sample).1.1.2.1 = T + (elapsed first : ℝ) at hc
    rw [← hc] at hm
    exact hAfter.trans_le (LCFSContinuingRecords.observe_bounds _ middle hm).1

/-- A source history on an arbitrary real-time window has its actual
source departure measure whenever it realizes the regular trace on that window. -/
theorem source_measure_of_trace (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n m : ℕ) (T S : ℝ) (hT : 0 ≤ T)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hEndBefore : ((next^[m]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ S)
    (hEndAfter : S < (next ((next^[m]) (LCFSTermination.sourceSample gaps))).1.1.2.1)
    (actions : List Action)
    (hTrace : Realizes (history ((next^[n]) (LCFSTermination.sourceSample gaps)) T) actions
      (history ((next^[m]) (LCFSTermination.sourceSample gaps)) S))
    (hStrict : ∀ event ∈ LCFSTimedReversal.observe T actions, T < event.1) :
    FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T actions)) =
      (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc T S) := by
  have hw := trace_window hTrace (by
    intro event he
    exact (LCFSContinuingRecords.history_events_bounded gaps hGaps n event he).trans hBefore) hStrict
  have hend := LCFSObservationDepartures.recorded_eq_source_cut gaps hGaps hStable hEmpty hClears
    m S hEndBefore hEndAfter
  rw [hend, Measure.restrict_restrict measurableSet_Ioc] at hw
  change (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict
    (Ioc T S ∩ Ioc 0 S) = FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T actions)) at hw
  have hi : Ioc T S ∩ Ioc 0 S = Ioc T S := by
    ext t
    simp only [mem_inter_iff, mem_Ioc]
    constructor
    · tauto
    · intro ht; exact ⟨ht, lt_of_le_of_lt hT ht.1, ht.2⟩
  rw [hi] at hw
  exact hw.symm

/-- Every sufficiently long source observation window contains an
actual empty reset and has the exact causal states and departure measure. -/
theorem eventually_reset_window (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ L : ℝ, T < L ∧ ∀ S : ℝ, L ≤ S →
      ∃ first second : List Action,
        REvolution (LCFSStationaryStack.current gaps T) first [] ∧
        REvolution [] second (LCFSStationaryStack.current gaps S) ∧
        (elapsed (first ++ second) : ℝ) = S - T ∧
        FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T (first ++ second))) =
          (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc T S) := by
  let source := LCFSTermination.sourceSample gaps
  have hReg : RegularRaw source := source_regular gaps hGaps
  have hMono := LCFSRealWindows.clock_monotone source hReg
  obtain ⟨n, hnBefore, hnAfter⟩ := LCFSObservationCut.exists_straddling gaps hGaps hFuture T hT
  obtain ⟨r, hrEmpty, hrTime⟩ := LCFSEventResets.exists_future_empty_event gaps hGaps hFuture hStable hEmpty hClears
    (next ((next^[n]) source)).1.1.2.1
  have hnr : n < r := by
    by_contra h
    have hc := hMono (show r ≤ n + 1 by omega)
    dsimp only at hc
    rw [Function.iterate_succ_apply'] at hc
    linarith
  have hTR : T < ((next^[r]) source).1.1.2.1 := hnAfter.trans hrTime
  let k := r - n - 1
  have hrEq : (next^[k + 1]) ((next^[n]) source) = (next^[r]) source := by
    rw [← Function.iterate_add_apply]
    congr 1
    dsimp only [k]
    omega
  obtain ⟨first, hFirst, hFirstStrict⟩ := cut_to_later_event_strict ((next^[n]) source)
    (regular_iterate hReg n) T hnBefore hnAfter k
  rw [hrEq] at hFirst
  refine ⟨((next^[r]) source).1.1.2.1, hTR, ?_⟩
  intro S hS
  obtain ⟨m, hmBefore, hmAfter⟩ := LCFSObservationCut.exists_straddling gaps hGaps hFuture S (hT.trans (hTR.le.trans hS))
  have hrm : r ≤ m := by
    by_contra h
    have hc := hMono (show m + 1 ≤ r by omega)
    dsimp only at hc
    rw [Function.iterate_succ_apply'] at hc
    linarith
  have hmEq : (next^[m - r]) ((next^[r]) source) = (next^[m]) source := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  obtain ⟨middle, hMiddle⟩ := LCFSContinuingExplorer.iterate_realizes ((next^[r]) source) (regular_iterate hReg r) (m - r)
  rw [hmEq] at hMiddle
  let last : List Action := [.service (Real.toNNReal (S - ((next^[m]) source).1.1.2.1))]
  have hLast : Realizes ((next^[m]) source).1.1 last (history ((next^[m]) source) S) :=
    partial_realizes _ (regular_iterate hReg m) S hmBefore hmAfter
  let second := middle ++ last
  have hSecond : Realizes ((next^[r]) source).1.1 second (history ((next^[m]) source) S) := hMiddle.append hLast
  have hTrace := hFirst.append hSecond
  refine ⟨first, second, ?_, ?_, ?_, ?_⟩
  · have hd := hFirst.dynamics
    rw [LCFSSourceReplay.cut_state gaps hGaps hStable hEmpty n T hnBefore hnAfter, hrEmpty] at hd
    exact hd
  · have hd := hSecond.dynamics
    rw [hrEmpty, LCFSSourceReplay.cut_state gaps hGaps hStable hEmpty m S hmBefore hmAfter] at hd
    exact hd
  · have hc := hTrace.clock_eq
    change S = T + (elapsed (first ++ second) : ℝ) at hc
    linarith
  · apply source_measure_of_trace gaps hGaps hStable hEmpty hClears n m T S hT hnBefore hmBefore hmAfter (first ++ second) hTrace
    intro event he
    rw [LCFSTimedReversal.observe_append] at he
    rcases List.mem_append.mp he with hf | hs
    · exact hFirstStrict event hf
    · have hc := hFirst.clock_eq
      change ((next^[r]) source).1.1.2.1 = T + (elapsed first : ℝ) at hc
      rw [← hc] at hs
      exact hTR.trans_le (LCFSContinuingRecords.observe_bounds _ second hs).1
end ButterflyQueues.LCFSResetWindows