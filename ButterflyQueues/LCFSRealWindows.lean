module
public import ButterflyQueues.LCFSWindowRecords
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSRealWindows
open LCFSStackReversal LCFSRegularTrace LCFSChronologicalTrace LCFSContinuingExplorer
  LCFSContinuingClock LCFSObservationCut BilateralRenewal

theorem clock_monotone (sample : LCFSTermination.Raw) (hReg : RegularRaw sample) :
    Monotone (fun n : ℕ => ((next^[n]) sample).1.1.2.1) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact next_clock_mono _ (regular_iterate hReg n)

/-- For every sufficiently late endpoint, the source-defined causal
queue admits an exact finite trace on the specified real-time window. -/
theorem eventually_source_window (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ L : ℝ, T < L ∧ ∀ S : ℝ, L ≤ S →
      ∃ actions : List Action,
        REvolution (LCFSStationaryStack.current gaps T) actions (LCFSStationaryStack.current gaps S) ∧
        (elapsed actions : ℝ) = S - T ∧
        FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures (LCFSTimedReversal.observe T actions)) =
          (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc T S) := by
  obtain ⟨n, hBefore, hAfter⟩ := exists_straddling gaps hGaps hFuture T hT
  refine ⟨(next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1, hAfter, ?_⟩
  intro S hS
  have hSnonneg : 0 ≤ S := hT.trans (hAfter.le.trans hS)
  obtain ⟨m, hmBefore, hmAfter⟩ := exists_straddling gaps hGaps hFuture S hSnonneg
  have hnm : n < m := by
    by_contra h
    have hm : m + 1 ≤ n + 1 := by omega
    have hc := clock_monotone (LCFSTermination.sourceSample gaps) (source_regular gaps hGaps) hm
    dsimp only at hc
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hc
    linarith
  let k := m - n - 1
  have heq : (next^[k + 1]) ((next^[n]) (LCFSTermination.sourceSample gaps)) =
      (next^[m]) (LCFSTermination.sourceSample gaps) := by
    rw [← Function.iterate_add_apply]
    congr 1
    dsimp only [k]
    omega
  exact LCFSWindowRecords.source_window gaps hGaps hStable hEmpty hClears n k T S hT hBefore hAfter
    (heq.symm ▸ hmBefore) (heq.symm ▸ hmAfter)
end ButterflyQueues.LCFSRealWindows