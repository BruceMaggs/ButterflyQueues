module
public import ButterflyQueues.LCFSRecordedDepartures

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSEmptyRoot
open LCFSResidualStack LCFSPastReset BilateralRenewal LCFSContinuingExplorer LCFSPacketParser

/-- At a genuine empty pre-arrival point, every earlier packet has
already departed in the source-defined LCFS lifetime construction. -/
theorem earlier_departure_le (arrival : ℤ → ℝ) (hStable : TwoSidedFifo.BackwardStable arrival)
    (root : ℤ) (hEmpty : TwoSidedFifo.waiting arrival root = 0) {i : ℤ} (hi : i < root) :
    LCFSSourcePaths.departure arrival i ≤ arrival root := by
  let n := (root - i).toNat
  have hnInt : (n : ℤ) = root - i := Int.toNat_of_nonneg (by omega)
  have hnPos : 0 < n := by omega
  have hBound := le_ciSup (Loynes.pastSum_bounded _ root (hStable root)) n
  change Loynes.pastSum (TwoSidedFifo.increment arrival) root n ≤ TwoSidedFifo.waiting arrival root at hBound
  rw [hEmpty, TwoSidedFifo.pastSum_eq, show root - (n : ℤ) = i by omega] at hBound
  have hClear : LCFSSourcePaths.Clears arrival i (n - 1) := by
    unfold LCFSSourcePaths.Clears
    rw [show n - 1 + 1 = n by omega, show i + (n : ℤ) = root by omega]
    linarith
  have hBusy : LCFSSourcePaths.busyCount arrival i ≤ n := by
    simpa only [show n - 1 + 1 = n by omega] using LCFSSourcePaths.busyCount_le_of_clears hClear
  have hReal : (LCFSSourcePaths.busyCount arrival i : ℝ) ≤ n := by exact_mod_cast hBusy
  unfold LCFSSourcePaths.departure
  linarith

/-- The two-sided residual stack is the actual forward queue run from
any genuine empty root, including after subsequent busy-period resets. -/
theorem stack_from_empty (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (root : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival root = 0) (n : ℕ) :
    stack arrival (root + (n : ℤ)) = run [1] (gapsFrom arrival root) n := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero, stack, distance_eq_zero_of_empty arrival root hEmpty, run]
  | succ n ih =>
    rw [show root + ((n + 1 : ℕ) : ℤ) = (root + (n : ℤ)) + 1 by omega,
      stack_recursion arrival hMono hStable, ih, run]
    congr 1
    simp only [gapsFrom, Nat.cast_zero, add_zero]

theorem current_from_empty {gaps : Gaps} (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (root : ℤ) (hEmpty : TwoSidedFifo.waiting (anchor gaps) root = 0) (n : ℕ) {time : ℝ}
    (hBracket : LCFSStationaryStack.Bracket gaps time (root + (n : ℤ))) :
    LCFSStationaryStack.current gaps time =
      serve (Real.toNNReal (time - anchor gaps (root + (n : ℤ))))
        (run [1] (gapsFrom (anchor gaps) root) n) := by
  rw [LCFSStationaryStack.current_eq hBracket,
    stack_from_empty (anchor gaps) (anchor_monotone gaps) hStable root hEmpty n]

def nonnegativeEquiv : ℕ ≃ {i : ℤ // 0 ≤ i} where
  toFun n := ⟨n, by omega⟩
  invFun i := i.1.toNat
  left_inv n := by simp
  right_inv i := by apply Subtype.ext; exact Int.toNat_of_nonneg i.2

theorem sum_int_of_negative_zero {E : Type*} [MeasurableSpace E]
    (μ : ℤ → Measure E) (hZero : ∀ i, i < 0 → μ i = 0) :
    Measure.sum μ = Measure.sum (fun n : ℕ => μ (n : ℤ)) := by
  rw [← Measure.sum_add_sum_compl {i : ℤ | 0 ≤ i} μ]
  have hNeg : (Measure.sum fun i : ↥({i : ℤ | 0 ≤ i}ᶜ) => μ i) = 0 := by
    apply Measure.sum_eq_zero.mpr
    intro i
    exact hZero i (by have := i.2; change ¬0 ≤ i.1 at this; omega)
  rw [hNeg, add_zero]
  exact (Measure.sum_comp_equiv nonnegativeEquiv (fun i : {i : ℤ // 0 ≤ i} => μ i)).symm

theorem nat_departures_positive (gaps : Gaps) (id : ℕ) :
    0 < LCFSSourcePaths.departure (anchor gaps) (id : ℤ) := by
  have hA := anchor_monotone gaps (show (0 : ℤ) ≤ id by omega)
  rw [anchor_zero] at hA
  exact hA.trans_lt (LCFSSourcePaths.departure_gt_arrival (anchor gaps) (id : ℤ))

theorem nat_restrict_eq (gaps : Gaps) (clock : ℝ) :
    (LCFSRecordedDepartures.natDepartures gaps).restrict (Iic clock) =
      (LCFSRecordedDepartures.natDepartures gaps).restrict (Ioc 0 clock) := by
  unfold LCFSRecordedDepartures.natDepartures FiniteCountingWindows.natMeasure
  rw [Measure.restrict_sum _ measurableSet_Iic, Measure.restrict_sum _ measurableSet_Ioc]
  apply congrArg Measure.sum
  funext id
  rw [restrict_dirac' measurableSet_Iic, restrict_dirac' measurableSet_Ioc]
  simp only [mem_Iic, mem_Ioc, nat_departures_positive gaps id, true_and]

/-- At an empty origin, the positive-time two-sided departure measure
is exactly the nonnegative-index departure measure used by finite replay. -/
theorem source_departure_restrict (gaps : Gaps) (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0) (clock : ℝ) :
    (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc 0 clock) =
      (LCFSRecordedDepartures.natDepartures gaps).restrict (Ioc 0 clock) := by
  unfold LCFSCycles.departureProcess LCFSSourcePaths.records
  rw [Measure.map_sum measurable_snd.aemeasurable]
  simp only [Measure.map_dirac, sub_zero]
  rw [Measure.restrict_sum _ measurableSet_Ioc]
  rw [sum_int_of_negative_zero _ (fun i hi => ?_)]
  · rw [LCFSRecordedDepartures.natDepartures, FiniteCountingWindows.natMeasure,
      Measure.restrict_sum _ measurableSet_Ioc]
  · rw [restrict_dirac' measurableSet_Ioc]
    have hD := earlier_departure_le (anchor gaps) hStable 0 hEmpty hi
    rw [anchor_zero] at hD
    simp only [mem_Ioc, not_lt.mpr hD, false_and, ite_false]

/-- Exact departure point-measure identification with the full original
two-sided source, at every finite event clock reached from an empty root. -/
theorem recorded_eq_source (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (n : ℕ) :
    let history := ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1
    FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures history.2.2) =
      (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict (Ioc 0 history.2.1) := by
  dsimp only
  rw [source_departure_restrict gaps hStable hEmpty]
  exact (LCFSRecordedDepartures.recorded_eq_nat_restrict gaps hGaps hClears n).trans (nat_restrict_eq gaps _)

end ButterflyQueues.LCFSEmptyRoot
