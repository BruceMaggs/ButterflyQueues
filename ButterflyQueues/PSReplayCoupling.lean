module
public import ButterflyQueues.PSNormalization
public import ButterflyQueues.PSServiceRegularity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSReplayCoupling
open PSServiceDynamics
open PSNormalization (Good execute replay)
open LCFSStackReversal (Action)

theorem execute_good (s : State) (hs : Good s) (a : Action) : Good (execute s a) := by
  cases a with
  | service h => exact ⟨serve_ordered h hs.1, serve_bound h 1 s hs.2⟩
  | departure => exact ⟨serve_ordered 0 hs.1, serve_bound 0 1 s hs.2⟩
  | arrival =>
      refine ⟨arrive_ordered 0 hs.1 hs.2, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact serve_bound 0 1 s hs.2 r h
      · have he : r = 1 := by simpa using h
        exact he.le

theorem execute_sum (s : State) (hs : Good s) (a : Action) :
    (execute s a).sum = match a with
      | .service h => s.sum - h
      | .arrival => s.sum + 1
      | .departure => s.sum := by
  cases a <;> simp [execute, arrive, sum_serve _ _ hs.1]

theorem execute_sum_mono (s t : State) (hs : Good s) (ht : Good t) (hw : s.sum ≤ t.sum) (a : Action) :
    (execute s a).sum ≤ (execute t a).sum := by
  rw [execute_sum s hs a, execute_sum t ht a]
  cases a with
  | service h => exact tsub_le_tsub_right hw h
  | arrival => exact add_le_add hw le_rfl
  | departure => exact hw

theorem execute_positive (s : State) (hs : Good s) (a : Action) : ∀ r ∈ execute s a, 0 < r := by
  cases a with
  | service h => exact serve_positive hs.1 h
  | departure => exact serve_positive hs.1 0
  | arrival =>
      intro r hr
      rcases List.mem_append.mp hr with h | h
      · exact serve_positive hs.1 0 r h
      · have he : r = 1 := by simpa using h
        rw [he]; exact zero_lt_one

theorem fold_good (actions : List Action) (s : State) (hs : Good s) : Good (actions.foldl execute s) := by
  induction actions generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih _ (execute_good s hs a)

theorem fold_positive (actions : List Action) (s : State) (hs : Good s) (hp : ∀ r ∈ s, 0 < r) :
    ∀ r ∈ actions.foldl execute s, 0 < r := by
  induction actions generalizing s with
  | nil => exact hp
  | cons a rest ih => exact ih _ (execute_good s hs a) (execute_positive s hs a)

theorem fold_sum_mono (actions : List Action) (s t : State) (hs : Good s) (ht : Good t) (hw : s.sum ≤ t.sum) :
    (actions.foldl execute s).sum ≤ (actions.foldl execute t).sum := by
  induction actions generalizing s t with
  | nil => exact hw
  | cons a rest ih => exact ih _ _ (execute_good s hs a) (execute_good t ht a) (execute_sum_mono s t hs ht hw a)

theorem replay_good (s : State) (hs : Good s) (actions : List Action) : Good (replay s actions) :=
  fold_good actions _ ⟨serve_ordered 0 hs.1, serve_bound 0 1 s hs.2⟩

theorem replay_positive (s : State) (hs : Good s) (actions : List Action) : ∀ r ∈ replay s actions, 0 < r :=
  fold_positive actions _ ⟨serve_ordered 0 hs.1, serve_bound 0 1 s hs.2⟩ (serve_positive hs.1 0)

theorem replay_sum_mono (s t : State) (hs : Good s) (ht : Good t) (hw : s.sum ≤ t.sum) (actions : List Action) :
    (replay s actions).sum ≤ (replay t actions).sum := by
  apply fold_sum_mono actions _ _ ⟨serve_ordered 0 hs.1, serve_bound 0 1 s hs.2⟩
    ⟨serve_ordered 0 ht.1, serve_bound 0 1 t ht.2⟩
  simpa only [sum_serve _ _ hs.1, sum_serve _ _ ht.1, tsub_zero] using hw

/-- A reference emptying forces every replay with no more initial work
to empty as well, irrespective of the individual residual configurations. -/
theorem replay_empty (s t : State) (hs : Good s) (ht : Good t) (hw : s.sum ≤ t.sum)
    (actions : List Action) (he : PSRegularTrace.Evolution t actions []) : replay s actions = [] := by
  have hActual := PSNormalization.Evolution_replay he ht
  have hsum := replay_sum_mono s t hs ht hw actions
  rw [hActual, serve_nil, List.sum_nil] at hsum
  have hp := replay_positive s hs actions
  cases hr : replay s actions with
  | nil => rfl
  | cons r rest =>
      have hpos : 0 < r := hp r (by rw [hr]; simp)
      rw [hr, List.sum_cons] at hsum
      exact False.elim ((not_le_of_gt hpos) (le_self_add.trans hsum))

theorem replay_append (s : State) (hs : Good s) (a b : List Action) :
    replay s (a ++ b) = replay (replay s a) b := by
  have hp := replay_positive s hs a
  have hz := PSServiceDynamics.serve_zero hp
  unfold replay at hz ⊢
  rw [List.foldl_append, hz]

/-- Exact full-state coalescence after a reference empty point. -/
theorem replay_coalesces (s t : State) (hs : Good s) (ht : Good t) (hw : s.sum ≤ t.sum)
    (a b : List Action) (he : PSRegularTrace.Evolution t a []) :
    replay s (a ++ b) = replay t (a ++ b) := by
  rw [replay_append s hs, replay_append t ht, replay_empty s t hs ht hw a he,
    PSNormalization.Evolution_replay he ht, serve_nil]
end ButterflyQueues.PSReplayCoupling