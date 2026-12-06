module
public import ButterflyQueues.PSReplayInput
public import ButterflyQueues.PSCutReconstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSClearingReconstruction
open PSRegularTrace
open PSNormalization (Good replay)
open LCFSStackReversal (Action elapsed reverseActions)
open LCFSArrivalReplay (observedArrivals observed_sorted observed_times)
open PSFiniteReconstruction (reconstruct Interior)

theorem reconstruct_actions (actions : List Action) :
    reconstruct (elapsed actions) (PSCutReconstruction.input actions) = replay [] actions := by
  unfold reconstruct PSCutReconstruction.input
  have hSorted := observed_sorted (0 : NNReal) actions
  simp only [NNReal.coe_zero] at hSorted
  rw [FinitePointDecoder.decode_counting _ hSorted]
  have hTimes := observed_times (0 : NNReal) actions
  simp only [NNReal.coe_zero] at hTimes
  rw [hTimes, List.map_map]
  have hId : Real.toNNReal ∘ (fun t : NNReal => (t : ℝ)) = id := funext (fun _ => Real.toNNReal_coe)
  rw [hId, List.map_id]
  have hRun := PSReplayInput.driven_replay actions [] (by simp [Good, UnitBound]) 0
  simpa only [zero_add] using hRun

theorem from_future_through_clear {original final : State} {first last : List Action}
    (hFirst : Evolution original first []) (hLast : Evolution [] last final)
    (hGood : Good final) (hi : Interior original) :
    flip (reconstruct (elapsed (first ++ last))
      (PSCutReconstruction.input (reverseActions (first ++ last)))) = original := by
  have hBefore : Good (flip final) := PSFiniteReconstruction.flip_good hGood
  have hClear : Evolution (flip final) (reverseActions last) [] := hLast.reversed
  have hWhole : Evolution (flip final) (reverseActions (first ++ last)) (flip original) :=
    (hFirst.append hLast).reversed
  have hReverse : reverseActions (first ++ last) = reverseActions last ++ reverseActions first := by
    simp [reverseActions]
  rw [← LCFSTimedReversal.elapsed_reverse (first ++ last), reconstruct_actions, hReverse]
  rw [PSReplayCoupling.replay_coalesces [] (flip final) (by simp [Good, UnitBound])
    hBefore (by simp) _ _ hClear, ← hReverse, PSNormalization.Evolution_replay hWhole hBefore]
  rw [PSServiceDynamics.serve_zero (fun r hr => (PSFiniteReconstruction.flip_interior hi r hr).1), flip_involutive]

theorem window_through_clear {original final : State} {first last : List Action}
    (hFirst : Evolution original first []) (hLast : Evolution [] last final)
    (hGood : Good final) (hi : Interior original) (μ : Measure ℝ)
    (hDepartures : μ.restrict (Ioc 0 (elapsed (first ++ last) : ℝ)) =
      FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures
        (LCFSTimedReversal.observe 0 (first ++ last)))) :
    PSFiniteReconstruction.windowState (elapsed (first ++ last)) μ = original := by
  unfold PSFiniteReconstruction.windowState LCFSFiniteReconstruction.windowInput
  rw [hDepartures, ← LCFSFiniteReconstruction.reflected_counting, ← LCFSTimedReversal.observe_reverse]
  exact from_future_through_clear hFirst hLast hGood hi
theorem from_past_through_clear {initial original : State} {first last : List Action}
    (hFirst : Evolution initial first []) (hLast : Evolution [] last original)
    (hGood : Good initial) (hi : Interior original) :
    reconstruct (elapsed (first ++ last)) (PSCutReconstruction.input (first ++ last)) = original := by
  rw [reconstruct_actions, PSReplayCoupling.replay_coalesces [] initial
    (by simp [Good, UnitBound]) hGood (by simp) _ _ hFirst,
    PSNormalization.Evolution_replay (hFirst.append hLast) hGood]
  exact PSServiceDynamics.serve_zero (fun r hr => (hi r hr).1)
end ButterflyQueues.PSClearingReconstruction