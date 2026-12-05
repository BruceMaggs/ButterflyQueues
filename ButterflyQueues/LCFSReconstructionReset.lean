module
public import ButterflyQueues.LCFSFiniteReconstruction

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSReconstructionReset
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace LCFSArrivalReplay LCFSFiniteReconstruction

theorem serve_sum (stack : State) : serve stack.sum stack = [] := by
  induction stack with
  | nil => rfl
  | cons r rest ih =>
    rw [List.sum_cons, serve, ite_eq_left le_self_add, add_tsub_cancel_left]
    exact ih

theorem execute_workload_mono (action : Action) {left right : State} (h : left.sum ≤ right.sum) :
    (execute action left).sum ≤ (execute action right).sum := by
  cases action with
  | service elapsed =>
    simp only [execute, sum_serve]
    exact tsub_le_tsub_right h elapsed
  | arrival =>
    simp only [execute, arrive, List.sum_cons, sum_serve, tsub_zero]
    exact add_le_add le_rfl h
  | departure => exact h

theorem replay_workload_mono {left right : State} (h : left.sum ≤ right.sum) (actions : List Action) :
    (replay left actions).sum ≤ (replay right actions).sum := by
  induction actions generalizing left right with
  | nil => exact h
  | cons action actions ih => exact ih (execute_workload_mono action h)

theorem execute_normalized (action : Action) {stack : State} (h : serve 0 stack = stack) :
    serve 0 (execute action stack) = execute action stack := by
  cases action with
  | service elapsed => exact normalize_serve elapsed stack
  | arrival => simp [execute, arrive, serve]
  | departure => exact h

theorem replay_normalized (initial : State) (actions : List Action) (h : serve 0 initial = initial) :
    serve 0 (replay initial actions) = replay initial actions := by
  induction actions generalizing initial with
  | nil => exact h
  | cons action actions ih => exact ih _ (execute_normalized action h)

theorem replay_append (initial : State) (first second : List Action) :
    replay initial (first ++ second) = replay (replay initial first) second := by
  induction first generalizing initial with
  | nil => rfl
  | cons action actions ih => exact ih (execute action initial)

/-- Empty-start replay is empty at every empty reset of a regular
reference trace, by workload monotonicity and work conservation. -/
theorem replay_empty_at_reset {initial : State} {actions : List Action}
    (hTrace : REvolution initial actions []) : replay [] actions = [] := by
  have hReference : replay (serve 0 initial) actions = [] := hTrace.replay
  have hBound := replay_workload_mono
    (show ([] : State).sum ≤ (serve 0 initial).sum from bot_le) actions
  rw [hReference, List.sum_nil] at hBound
  have hZero : (replay [] actions).sum = 0 := le_antisymm hBound bot_le
  calc
    replay [] actions = serve 0 (replay [] actions) := (replay_normalized [] actions rfl).symm
    _ = serve (replay [] actions).sum (replay [] actions) := by rw [hZero]
    _ = [] := serve_sum _

theorem reconstruct_eq_replay (actions : List Action) :
    reconstruct (elapsed actions) (FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 actions))) =
      replay [] actions := by
  unfold reconstruct
  have hSorted := observed_sorted (0 : ℝ≥0) actions
  have hTimes := observed_times (0 : ℝ≥0) actions
  simp only [NNReal.coe_zero] at hSorted hTimes
  rw [FinitePointDecoder.decode_counting _ hSorted, hTimes, List.map_map]
  have hId : Real.toNNReal ∘ (fun t : ℝ≥0 => (t : ℝ)) = id := funext (fun _ => Real.toNNReal_coe)
  rw [hId, List.map_id]
  simpa only [zero_add] using (replay_eq_driven [] 0 actions rfl).symm

/-- Once a regular trace passes through an empty reset, reconstruction
from its arrivals forgets every job present at the start of the window. -/
theorem reconstruct_after_reset {initial final : State} {beforePart afterPart : List Action}
    (hPrefix : REvolution initial beforePart []) (hSuffix : REvolution [] afterPart final)
    (hFinal : Interior final) :
    reconstruct (elapsed (beforePart ++ afterPart))
      (FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 (beforePart ++ afterPart)))) = final := by
  rw [reconstruct_eq_replay, replay_append, replay_empty_at_reset hPrefix]
  have h := hSuffix.replay
  change replay [] afterPart = serve 0 final at h
  rw [h, hFinal.normalize]

/-- A future window only needs to contain an empty queue time. The queue
at the window's far endpoint may be nonempty: the reversed replay forgets
that endpoint state when it crosses the empty reset. -/
theorem window_state_after_reset {original endpoint : State} {first second : List Action}
    (hFirst : REvolution original first []) (hSecond : REvolution [] second endpoint)
    (hOriginal : Interior original) (μ : Measure ℝ)
    (hDepartures : μ.restrict (Set.Ioc 0 (elapsed (first ++ second) : ℝ)) =
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe 0 (first ++ second)))) :
    windowState (elapsed (first ++ second)) μ = original := by
  have hRevFirst : REvolution [] (reverseActions first) (flip original) := hFirst.reversed
  have hRevSecond : REvolution (flip endpoint) (reverseActions second) [] := hSecond.reversed
  have hReconstruct := reconstruct_after_reset hRevSecond hRevFirst hOriginal.flip
  have hReverse : reverseActions (first ++ second) = reverseActions second ++ reverseActions first := by
    simp only [reverseActions, List.reverse_append, List.map_append]
  rw [← hReverse, LCFSTimedReversal.elapsed_reverse] at hReconstruct
  unfold windowState windowInput
  rw [hDepartures, ← reflected_counting, ← LCFSTimedReversal.observe_reverse,
    hReconstruct, flip_involutive]

end ButterflyQueues.LCFSReconstructionReset
