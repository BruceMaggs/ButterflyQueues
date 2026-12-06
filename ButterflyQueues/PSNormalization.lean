module
public import ButterflyQueues.PSServiceSemigroup
public import ButterflyQueues.PSPhysicalTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSNormalization
open PSServiceDynamics (State serve drain serve_cons)
open PSRegularTrace (load Flow UnitBound)

@[simp] theorem serve_zero_cons_zero (rest : State) : serve 0 (0 :: rest) = serve 0 rest := by
  rw [serve_cons]
  simp [PSServiceDynamics.nextCompletion, drain, PSServiceDynamics.head_cons]

theorem drain_load (h : NNReal) (state : State) :
    drain (h / (state.length : NNReal)) (load h state) = state := by
  simp only [drain, load, List.map_map]
  conv_rhs => rw [← List.map_id state]
  apply List.map_congr_left
  intro r _
  change h / (state.length : NNReal) + r - h / (state.length : NNReal) = r
  simp

theorem ordered_of_load {h : NNReal} {state : State}
    (hs : (load h state).Pairwise (· ≤ ·)) : state.Pairwise (· ≤ ·) := by
  have hh := List.pairwise_map.mp hs
  exact hh.imp (fun hxy => le_of_add_le_add_left hxy)

theorem serve_load (h : NNReal) (after : State) (hOrder : after.Pairwise (· ≤ ·)) :
    serve h (load h after) = serve 0 after := by
  cases after with
  | nil => rfl
  | cons r rest =>
      let n : NNReal := ((r :: rest).length : NNReal)
      let a : NNReal := h / n
      have hn : n ≠ 0 := by simp [n]
      have hCancel : n * a = h := by dsimp [a]; field_simp
      have hLen : (load h (r :: rest)).length = (r :: rest).length := PSRegularTrace.length_load _ _
      have hLoad : load h (r :: rest) = (a + r) :: rest.map (fun x => a + x) := rfl
      have hCost : PSServiceDynamics.nextCompletion ((a + r) :: rest.map (fun x => a + x)) = h + n * r := by
        rw [PSServiceDynamics.nextCompletion, PSServiceDynamics.head_cons]
        simp only [List.length_cons, List.length_map]
        change n * (a + r) = _
        rw [mul_add, hCancel]
      by_cases hr : r = 0
      · subst r
        rw [hLoad, serve_cons, hCost]
        simp only [mul_zero, add_zero, le_refl, ↓reduceIte, tsub_self]
        rw [serve_zero_cons_zero]
        congr 1
        simp [drain, List.map_map, Function.comp_def]
      · have hrPos : 0 < r := pos_iff_ne_zero.mpr hr
        have hGt : h < PSServiceDynamics.nextCompletion (load h (r :: rest)) := by
          rw [hLoad, hCost]
          exact lt_add_of_pos_right h (mul_pos (by simp [n]) hrPos)
        rw [PSServiceDynamics.serve_before_completion _ _ hGt, hLen, drain_load]
        symm
        apply PSServiceDynamics.serve_zero
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrPos
        · exact hrPos.trans_le ((List.pairwise_cons.mp hOrder).1 x hx)

theorem Flow.normalized {h : NNReal} {before after : State} (hf : Flow h before after)
    (hOrder : before.Pairwise (· ≤ ·)) : serve h before = serve 0 after := by
  cases hf with
  | idle => rfl
  | busy after hn hb => exact serve_load h after (ordered_of_load hOrder)

theorem serve_zero_append_one (state : State) : serve 0 (state ++ [1]) = serve 0 state ++ [1] := by
  induction state with
  | nil => simp [PSServiceDynamics.serve_zero (by simp : ∀ r ∈ ([1] : State), 0 < r)]
  | cons r rest ih =>
      by_cases hr : r = 0
      · subst r
        simpa only [List.cons_append, serve_zero_cons_zero] using ih
      · have hA : 0 < PSServiceDynamics.nextCompletion (r :: rest) := by
          rw [PSServiceDynamics.nextCompletion, PSServiceDynamics.head_cons]
          exact mul_pos (by simp) (pos_iff_ne_zero.mpr hr)
        have hB : 0 < PSServiceDynamics.nextCompletion (r :: (rest ++ [1])) := by
          rw [PSServiceDynamics.nextCompletion, PSServiceDynamics.head_cons]
          exact mul_pos (by simp) (pos_iff_ne_zero.mpr hr)
        simp only [List.cons_append]
        rw [PSServiceDynamics.serve_before_completion 0 _ hA,
          PSServiceDynamics.serve_before_completion 0 _ hB]
        simp [drain]

def Good (state : State) : Prop := state.Pairwise (· ≤ ·) ∧ UnitBound state

theorem Flow.preserves {h : NNReal} {before after : State} (hf : Flow h before after) (hg : Good before) : Good after := by
  cases hf with
  | idle => exact hg
  | busy after hn hb => exact ⟨ordered_of_load hg.1, PSRegularTrace.unit_of_load hb⟩

theorem Step_preserves {before after : State} {action : LCFSStackReversal.Action}
    (hs : PSRegularTrace.Step before action after) (hg : Good before) : Good after := by
  cases hs with
  | service hf => exact Flow.preserves hf hg
  | arrival =>
      constructor
      · apply List.pairwise_append.mpr
        exact ⟨hg.1, by simp, fun r hr x hx => by
          have : x = 1 := by simpa using hx
          subst x
          exact hg.2 r hr⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hg.2 r hr
        · have : r = 1 := by simpa using hr
          exact this.le
  | departure => exact ⟨(List.pairwise_cons.mp hg.1).2, fun r hr => hg.2 r (List.mem_cons_of_mem _ hr)⟩

def execute (initial : State) : LCFSStackReversal.Action → State
  | .service h => serve h initial
  | .arrival => PSServiceDynamics.arrive 0 initial
  | .departure => serve 0 initial

theorem normalize_twice (state : State) (hOrder : state.Pairwise (· ≤ ·)) :
    serve 0 (serve 0 state) = serve 0 state := by
  rw [PSServiceDynamics.serve_add state hOrder, add_zero]

theorem Step_normalized {before after : State} {action : LCFSStackReversal.Action}
    (hs : PSRegularTrace.Step before action after) (hg : Good before) :
    execute (serve 0 before) action = serve 0 after := by
  cases hs with
  | service hf =>
      change serve _ (serve 0 before) = _
      rw [PSServiceDynamics.serve_add before hg.1, zero_add]
      exact Flow.normalized hf hg.1
  | arrival =>
      change serve 0 (serve 0 before) ++ [1] = serve 0 (before ++ [1])
      rw [normalize_twice before hg.1, serve_zero_append_one]
  | departure =>
      change serve 0 (serve 0 (0 :: after)) = serve 0 after
      rw [serve_zero_cons_zero, normalize_twice after (List.pairwise_cons.mp hg.1).2]

def replay (initial : State) (actions : List LCFSStackReversal.Action) : State :=
  actions.foldl execute (serve 0 initial)

theorem Evolution_replay {before after : State} {actions : List LCFSStackReversal.Action}
    (hs : PSRegularTrace.Evolution before actions after) (hg : Good before) :
    replay before actions = serve 0 after := by
  induction hs with
  | nil => rfl
  | @cons before middle after action actions step tail ih =>
      change actions.foldl execute (execute (serve 0 before) action) = _
      rw [Step_normalized step hg]
      exact ih (Step_preserves step hg)

/-- Arrival, service, and completion actions of any valid finite PS path
uniquely determine the full normalized residual state. -/
theorem Evolution_normalized_unique {initial first second : State} {actions : List LCFSStackReversal.Action}
    (hFirst : PSRegularTrace.Evolution initial actions first)
    (hSecond : PSRegularTrace.Evolution initial actions second) (hg : Good initial) :
    serve 0 first = serve 0 second :=
  (Evolution_replay hFirst hg).symm.trans (Evolution_replay hSecond hg)
end ButterflyQueues.PSNormalization