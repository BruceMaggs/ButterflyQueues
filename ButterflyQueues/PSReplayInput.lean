module
public import ButterflyQueues.PSReplayCoupling
public import ButterflyQueues.PSArrivalReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSReplayInput
open PSServiceDynamics
open PSNormalization (Good execute replay)
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times times_ge)

theorem replay_cons (s : State) (hs : Good s) (a : Action) (rest : List Action) :
    replay s (a :: rest) = replay (execute (serve 0 s) a) rest := by
  have he := PSReplayCoupling.replay_append s hs [a] rest
  simpa only [List.singleton_append, replay, List.foldl_cons, List.foldl_nil] using he

theorem replay_normalize (s : State) (hs : Good s) (actions : List Action) :
    replay (serve 0 s) actions = replay s actions := by
  unfold replay
  rw [PSNormalization.normalize_twice s hs.1]

/-- Explicit completion annotations do not affect chronological PS
replay: the full state depends only on arrival times and total elapsed time. -/
theorem driven_replay (actions : List Action) (s : State) (hs : Good s) (clock : NNReal) :
    PSArrivalReplay.driven clock s (times clock actions) (clock + elapsed actions) = replay s actions := by
  induction actions generalizing s clock with
  | nil => simp [times, elapsed, PSArrivalReplay.driven, replay]
  | cons a rest ih =>
      cases a with
      | service h =>
          simp only [times, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration]
          rw [← add_assoc, PSArrivalReplay.driven_shift clock h s hs.1 _ _ (times_ge _ _) le_self_add]
          rw [ih _ ⟨serve_ordered h hs.1, serve_bound h 1 s hs.2⟩]
          rw [replay_cons s hs]
          change replay (serve h s) rest = replay (serve h (serve 0 s)) rest
          rw [PSServiceDynamics.serve_add s hs.1, zero_add]
      | arrival =>
          simp only [times, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration, zero_add,
            PSArrivalReplay.driven, tsub_self]
          have hg := PSReplayCoupling.execute_good s hs .arrival
          change Good (arrive 0 s) at hg
          rw [ih (arrive 0 s) hg clock, replay_cons s hs]
          change replay (arrive 0 s) rest = replay (arrive 0 (serve 0 s)) rest
          simp only [arrive]
          rw [PSNormalization.normalize_twice s hs.1]
      | departure =>
          simp only [times, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration, zero_add]
          rw [ih s hs, replay_cons s hs]
          change replay s rest = replay (serve 0 (serve 0 s)) rest
          rw [PSNormalization.normalize_twice s hs.1, replay_normalize s hs]

/-- A finite arrival-only reconstruction agrees with any reference trace
after a clearing which erases its starting configuration. -/
theorem reconstruction_coalesces (s t : State) (hs : Good s) (ht : Good t) (hw : s.sum ≤ t.sum)
    (a b : List Action) (he : PSRegularTrace.Evolution t a []) (clock : NNReal) :
    PSArrivalReplay.driven clock s (times clock (a ++ b)) (clock + elapsed (a ++ b)) =
      replay [] b := by
  rw [driven_replay _ s hs clock, PSReplayCoupling.replay_append s hs,
    PSReplayCoupling.replay_empty s t hs ht hw a he]
end ButterflyQueues.PSReplayInput