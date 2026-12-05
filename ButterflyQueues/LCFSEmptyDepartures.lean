module
public import ButterflyQueues.LCFSEmptyWindow
public import ButterflyQueues.LCFSRebase
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSEmptyDepartures
open BilateralRenewal

def full (arrival : ℤ → ℝ) : Measure ℝ :=
  Measure.sum (fun i : ℤ => Measure.dirac (LCFSSourcePaths.departure arrival i))

/-- Departures of the queue started empty at arrival `first`, retaining
the absolute clock. LCFS packet lifetimes depend only on future arrivals. -/
def replay (arrival : ℤ → ℝ) (first : ℤ) : Measure ℝ :=
  Measure.sum (fun n : ℕ => Measure.dirac (LCFSSourcePaths.departure arrival (first + (n : ℤ))))

theorem full_eq_source (gaps : Gaps) :
    full (anchor gaps) = LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0)) := by
  unfold full LCFSCycles.departureProcess LCFSSourcePaths.records
  rw [Measure.map_sum measurable_snd.aemeasurable]
  simp only [Measure.map_dirac, sub_zero]

/-- The replay measure is the already proved chronological explorer's
natural-index output, after rebasing its first arrival and restoring time. -/
theorem replay_eq_nat (gaps : Gaps) (first : ℤ) :
    replay (anchor gaps) first =
      (LCFSRecordedDepartures.natDepartures (LCFSRebase.rebase gaps first)).map
        (fun t => t + anchor gaps first) := by
  unfold replay LCFSRecordedDepartures.natDepartures FiniteCountingWindows.natMeasure
  rw [Measure.map_sum (show Measurable (fun t : ℝ => t + anchor gaps first) from
    measurable_id.add measurable_const).aemeasurable]
  simp only [Measure.map_dirac, LCFSRebase.anchor_eq, LCFSSourcePaths.departure_translate,
    LCFSSourcePaths.departure_relabel]
  congr 1
  funext n
  congr 1
  simp only [neg_add_cancel_right, add_comm (n : ℤ) first]

theorem shift_restrict (μ : Measure ℝ) (clock offset : ℝ) :
    (μ.restrict (Iic clock)).map (fun t => t + offset) =
      (μ.map (fun t => t + offset)).restrict (Iic (clock + offset)) := by
  have hm : Measurable (fun t : ℝ => t + offset) := measurable_id.add measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
    Measure.map_apply hm (hs.inter measurableSet_Iic)]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Iic, add_le_add_iff_right]

/-- The actual finite chronological explorer, started empty at any
arrival index, records exactly the corresponding replay departures. -/
theorem recorded_replay (gaps : Gaps) (hGaps : ∀ j, 0 < (gaps j : ℝ))
    (hClears : ∀ j : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) j k)
    (first : ℤ) (n : ℕ) :
    let history := ((LCFSContinuingExplorer.next^[n])
      (LCFSTermination.sourceSample (LCFSRebase.rebase gaps first))).1.1
    (FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures history.2.2)).map
        (fun t => t + anchor gaps first) =
      (replay (anchor gaps) first).restrict (Iic (history.2.1 + anchor gaps first)) := by
  dsimp only
  rw [LCFSRecordedDepartures.recorded_eq_nat_restrict (LCFSRebase.rebase gaps first)
    (show ∀ j, 0 < (LCFSRebase.rebase gaps first j : ℝ) from fun j => hGaps (j + first))
    (LCFSRebase.clears gaps hClears first) n,
    shift_restrict, ← replay_eq_nat]

/-- At a genuine empty point, omitting any earlier input packets has
no effect on any subsequent departure point measure. -/
theorem restrict_after_empty (arrival : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable arrival) (root : ℤ)
    (hEmpty : TwoSidedFifo.waiting arrival root = 0) (first : ℤ) (hFirst : first ≤ root) :
    (replay arrival first).restrict (Ioi (arrival root)) =
      (full arrival).restrict (Ioi (arrival root)) := by
  unfold full replay
  rw [Measure.restrict_sum _ measurableSet_Ioi, Measure.restrict_sum _ measurableSet_Ioi]
  rw [← Measure.sum_comp_equiv (Equiv.addRight first)
    (fun i : ℤ => (Measure.dirac (LCFSSourcePaths.departure arrival i)).restrict (Ioi (arrival root)))]
  rw [LCFSEmptyRoot.sum_int_of_negative_zero _ (fun i hi => ?_)]
  · congr 1
    funext n
    change (Measure.dirac (LCFSSourcePaths.departure arrival (first + (n : ℤ)))).restrict _ =
      (Measure.dirac (LCFSSourcePaths.departure arrival ((n : ℤ) + first))).restrict _
    rw [add_comm first (n : ℤ)]
  · change (Measure.dirac (LCFSSourcePaths.departure arrival (i + first))).restrict _ = 0
    rw [restrict_dirac' measurableSet_Ioi]
    have hD := LCFSEmptyRoot.earlier_departure_le arrival hStable root hEmpty
      (show i + first < root by omega)
    simp only [mem_Ioi, not_lt.mpr hD, ite_false]

/-- One past cutoff gives exact equality of all future departure
windows for every earlier empty-start truncation. -/
theorem eventually_departures (arrival : ℤ → ℝ) (hMono : Monotone arrival)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) :
    ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first ≤ root →
      (replay arrival first).restrict (Ioi (arrival i)) =
        (full arrival).restrict (Ioi (arrival i)) := by
  obtain ⟨n, hn⟩ := LCFSPastReset.exists_past_empty arrival hStable i
  refine ⟨i - (n : ℤ), by omega, ?_⟩
  intro first hFirst
  have h := restrict_after_empty arrival hStable (i - (n : ℤ)) hn first hFirst
  have hSub : Ioi (arrival i) ⊆ Ioi (arrival (i - (n : ℤ))) := by
    intro t ht
    exact lt_of_le_of_lt (hMono (by omega)) ht
  have h' := congrArg (fun μ : Measure ℝ => μ.restrict (Ioi (arrival i))) h
  simpa only [Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr hSub] using h'
/-- Exact agreement with the stationary source for every finite
chronological history in every sufficiently early empty-start replay.
Only the observed future window is retained; no packet-identity coupling
between service disciplines is used. -/
theorem eventually_recorded (gaps : Gaps) (hGaps : ∀ j, 0 < (gaps j : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hClears : ∀ j : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) j k) (i : ℤ) :
    ∃ root : ℤ, root ≤ i ∧ ∀ first : ℤ, first ≤ root → ∀ n : ℕ,
      let history := ((LCFSContinuingExplorer.next^[n])
        (LCFSTermination.sourceSample (LCFSRebase.rebase gaps first))).1.1
      ((FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures history.2.2)).map
        (fun t => t + anchor gaps first)).restrict (Ioi (anchor gaps i)) =
        (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict
          (Ioi (anchor gaps i) ∩ Iic (history.2.1 + anchor gaps first)) := by
  obtain ⟨root, hRoot, hFuture⟩ := eventually_departures (anchor gaps)
    (anchor_monotone gaps) hStable i
  refine ⟨root, hRoot, ?_⟩
  intro first hFirst n
  dsimp only
  rw [recorded_replay gaps hGaps hClears first n]
  have h := congrArg (fun μ : Measure ℝ => μ.restrict
    (Iic (((LCFSContinuingExplorer.next^[n])
      (LCFSTermination.sourceSample (LCFSRebase.rebase gaps first))).1.1.2.1 + anchor gaps first)))
    (hFuture first hFirst)
  rw [Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, full_eq_source] at h
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm]
  exact h
end ButterflyQueues.LCFSEmptyDepartures
