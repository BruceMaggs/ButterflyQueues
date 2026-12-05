module
public import ButterflyQueues.LCFSResetWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSShiftedWindows
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSFiniteReconstruction
  QuasiReversibleNode BilateralRenewal

theorem observed_shift (h : ℝ) (events : List LCFSTimedReversal.Event) :
    observedDepartures (events.map (LCFSTimedReversal.shift h)) =
      (observedDepartures events).map (fun t => t + h) := by
  simp only [observedDepartures, List.filterMap_map, List.map_filterMap]
  apply congrArg (fun f => events.filterMap f)
  funext event
  rcases event with ⟨t, b⟩
  cases b <;> rfl

theorem departure_count_shift (T : ℝ) (actions : List Action) :
    FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe 0 actions)) =
      (FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T actions))).map (fun t => t - T) := by
  have hs := LCFSTimedReversal.observe_shift T (-T) actions
  rw [add_neg_cancel] at hs
  rw [hs, observed_shift, FiniteCounting.counting_map _ _ (show Measurable (fun t : ℝ => t + -T) from measurable_id.add_const _)]
  rfl

theorem centered_restrict (μ : Measure ℝ) (T H : ℝ) :
    (centered T μ).restrict (Ioc 0 H) = (μ.restrict (Ioc T (T + H))).map (fun t => t - T) := by
  unfold centered
  rw [Measure.restrict_map (show Measurable (fun t : ℝ => t - T) from measurable_id.sub_const T) measurableSet_Ioc]
  congr 2
  ext t
  simp only [mem_preimage, mem_Ioc]
  constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]

theorem centered_window_departures (μ : Measure ℝ) (T : ℝ) (actions : List Action)
    (hDepartures : FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T actions)) =
      μ.restrict (Ioc T (T + (elapsed actions : ℝ)))) :
    (centered T μ).restrict (Ioc 0 (elapsed actions : ℝ)) =
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe 0 actions)) := by
  rw [centered_restrict, ← hDepartures, ← departure_count_shift]

/-- With its true source law, a long enough future departure window
reconstructs the entire causal residual stack at any regular observation
following an empty root. This is eventual exact equality, not convergence
of workloads or of queue lengths. -/
theorem eventually_reconstruct (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (T : ℝ) (hT : 0 ≤ T) (hInterior : Interior (LCFSStationaryStack.current gaps T)) :
    ∃ M : ℝ, 0 < M ∧ ∀ H : ℝ≥0, M ≤ (H : ℝ) →
      windowState H (centered T (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0)))) =
        LCFSStationaryStack.current gaps T := by
  obtain ⟨L, hTL, hWindows⟩ := LCFSResetWindows.eventually_reset_window gaps hGaps hFuture hStable hEmpty hClears T hT
  refine ⟨L - T, sub_pos.mpr hTL, ?_⟩
  intro H hH
  obtain ⟨first, second, hFirst, hSecond, hElapsed, hDepartures⟩ := hWindows (T + H) (by linarith)
  have hTime : (elapsed (first ++ second) : ℝ) = (H : ℝ) := by linarith
  have hDuration : elapsed (first ++ second) = H := NNReal.coe_injective hTime
  have hDepartureWindow : FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe T (first ++ second))) =
      (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))).restrict
        (Ioc T (T + (elapsed (first ++ second) : ℝ))) := by
    rw [hTime]; exact hDepartures
  have hResult := LCFSReconstructionReset.window_state_after_reset hFirst hSecond hInterior
    (centered T (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))))
    (centered_window_departures _ T (first ++ second) hDepartureWindow)
  rwa [hDuration] at hResult
end ButterflyQueues.LCFSShiftedWindows