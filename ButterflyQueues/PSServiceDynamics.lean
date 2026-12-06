module
public import ButterflyQueues.FiniteListSpace
public import ButterflyQueues.SymmetricService
public import Mathlib.Data.List.Pairwise
public import Mathlib.Algebra.Order.BigOperators.Group.List
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSServiceDynamics

/-- Residuals are maintained in increasing order. Equal service preserves
this order; a new unit job is appended at the right. -/
abbrev State := List NNReal

def drain (amount : NNReal) (state : State) : State := state.map (fun r => r - amount)

def head (state : State) : NNReal := state[0]?.getD 0

@[simp] theorem head_cons (r : NNReal) (rest : State) : head (r :: rest) = r := rfl

def nextCompletion (state : State) : NNReal := (state.length : NNReal) * head state

/-- A bounded evaluator computes completions rather than accepting a
postulated service trace. Each completion removes one smallest residual. -/
def serveSteps : ℕ → NNReal → State → State
  | 0, _, state => state
  | fuel + 1, elapsed, state =>
      if state.length = 0 then [] else
      if nextCompletion state ≤ elapsed then
        serveSteps fuel (elapsed - nextCompletion state) (drain (head state) (state.drop 1))
      else drain (elapsed / (state.length : NNReal)) state

def serve (elapsed : NNReal) (state : State) : State := serveSteps state.length elapsed state

def arrive (elapsed : NNReal) (state : State) : State := serve elapsed state ++ [1]

theorem measurable_drain : Measurable (fun data : NNReal × State => drain data.1 data.2) :=
  FiniteListSpace.measurable_map _ measurable_snd _ (measurable_snd.sub measurable_fst.fst)

theorem measurable_head : Measurable head := FiniteListSpace.measurable_getD 0

theorem measurable_nextCompletion : Measurable nextCompletion :=
  ((measurable_of_countable (fun n : ℕ => (n : NNReal))).comp
    FiniteListSpace.measurable_length).mul measurable_head

theorem measurable_serveSteps (fuel : ℕ) :
    Measurable (fun data : NNReal × State => serveSteps fuel data.1 data.2) := by
  induction fuel with
  | zero => exact measurable_snd
  | succ fuel ih =>
      have hCost := measurable_nextCompletion.comp (measurable_snd : Measurable (Prod.snd : NNReal × State → State))
      have hLength := FiniteListSpace.measurable_length.comp (measurable_snd : Measurable (Prod.snd : NNReal × State → State))
      have hNat : Measurable (fun data : NNReal × State => (data.2.length : NNReal)) :=
        (measurable_of_countable (fun n : ℕ => (n : NNReal))).comp hLength
      have hTail := (FiniteListSpace.measurable_drop 1).comp
        (measurable_snd : Measurable (Prod.snd : NNReal × State → State))
      exact Measurable.ite (measurableSet_eq_fun hLength measurable_const) measurable_const
        (Measurable.ite (measurableSet_le hCost measurable_fst)
          (ih.comp ((measurable_fst.sub hCost).prodMk (measurable_drain.comp
            ((measurable_head.comp measurable_snd).prodMk hTail))))
          (measurable_drain.comp ((measurable_fst.div hNat).prodMk measurable_snd)))

theorem measurable_serve : Measurable (fun data : NNReal × State => serve data.1 data.2) := by
  exact FiniteListSpace.measurable_eval
    (fun data : NNReal × State => fun fuel => serveSteps fuel data.1 data.2)
    measurable_serveSteps (fun data => data.2.length)
    (FiniteListSpace.measurable_length.comp measurable_snd)

theorem measurable_arrive : Measurable (fun data : NNReal × State => arrive data.1 data.2) :=
  FiniteListSpace.measurable_append.comp (measurable_serve.prodMk measurable_const)

@[simp] theorem length_drain (amount : NNReal) (state : State) :
    (drain amount state).length = state.length := by simp [drain]

@[simp] theorem serve_nil (elapsed : NNReal) : serve elapsed [] = [] := rfl

theorem length_serveSteps_le (fuel : ℕ) (elapsed : NNReal) (state : State) :
    (serveSteps fuel elapsed state).length ≤ state.length := by
  induction fuel generalizing elapsed state with
  | zero => exact le_rfl
  | succ fuel ih =>
      unfold serveSteps
      split_ifs with hEmpty hComplete
      · exact Nat.zero_le _
      · exact (ih _ _).trans (by simp)
      · simp

theorem length_serve_le (elapsed : NNReal) (state : State) :
    (serve elapsed state).length ≤ state.length := length_serveSteps_le _ _ _

theorem drain_ordered (amount : NNReal) {state : State} (h : state.Pairwise (· ≤ ·)) :
    (drain amount state).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  exact h.imp (fun hxy => tsub_le_tsub_right hxy amount)

theorem serveSteps_ordered (fuel : ℕ) (elapsed : NNReal) {state : State}
    (h : state.Pairwise (· ≤ ·)) : (serveSteps fuel elapsed state).Pairwise (· ≤ ·) := by
  induction fuel generalizing elapsed state with
  | zero => exact h
  | succ fuel ih =>
      unfold serveSteps
      split_ifs with hEmpty hComplete
      · simp
      · exact ih _ (drain_ordered _ h.drop)
      · exact drain_ordered _ h

theorem serve_ordered (elapsed : NNReal) {state : State} (h : state.Pairwise (· ≤ ·)) :
    (serve elapsed state).Pairwise (· ≤ ·) := serveSteps_ordered _ _ h


theorem sum_drain_add (amount : NNReal) (state : State) (h : ∀ r ∈ state, amount ≤ r) :
    (drain amount state).sum + (state.length : NNReal) * amount = state.sum := by
  induction state with
  | nil => simp [drain]
  | cons r rest ih =>
      have hr : amount ≤ r := h _ (by simp)
      have hRest := ih (fun x hx => h x (by simp [hx]))
      simp only [drain, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
      calc
        _ = (r - amount + amount) + ((rest.map (fun x => x - amount)).sum + (rest.length : NNReal) * amount) := by ring
        _ = _ := by rw [tsub_add_cancel_of_le hr, hRest]

theorem sum_drain_tail (r : NNReal) (rest : State) (h : ∀ x ∈ rest, r ≤ x) :
    (drain r rest).sum + ((rest.length + 1 : ℕ) : NNReal) * r = r + rest.sum := by
  have hs := sum_drain_add r rest h
  push_cast
  calc
    _ = r + ((drain r rest).sum + (rest.length : NNReal) * r) := by ring
    _ = _ := by rw [hs]

theorem sum_serveSteps (fuel : ℕ) (elapsed : NNReal) (state : State)
    (hFuel : state.length ≤ fuel) (hOrder : state.Pairwise (· ≤ ·)) :
    (serveSteps fuel elapsed state).sum = state.sum - elapsed := by
  induction fuel generalizing elapsed state with
  | zero =>
      have : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state
      simp [serveSteps]
  | succ fuel ih =>
      cases state with
      | nil => simp [serveSteps]
      | cons r rest =>
          have hMin : ∀ x ∈ rest, r ≤ x := (List.pairwise_cons.mp hOrder).1
          have hRestOrder := (List.pairwise_cons.mp hOrder).2
          have hCount : (0 : NNReal) < ((rest.length + 1 : ℕ) : NNReal) := by positivity
          change (if (r :: rest).length = 0 then [] else
            if nextCompletion (r :: rest) ≤ elapsed then
              serveSteps fuel (elapsed - nextCompletion (r :: rest)) (drain (head (r :: rest)) rest)
            else drain (elapsed / ((r :: rest).length : NNReal)) (r :: rest)).sum = _
          rw [ite_eq_right (by simp)]
          by_cases hComplete : nextCompletion (r :: rest) ≤ elapsed
          · rw [ite_eq_left hComplete]
            change (serveSteps fuel (elapsed - nextCompletion (r :: rest)) (drain r rest)).sum = _
            rw [ih _ _ (by simp_all) (drain_ordered _ hRestOrder)]
            have hTotal := sum_drain_tail r rest hMin
            change (drain r rest).sum + nextCompletion (r :: rest) = (r :: rest).sum at hTotal
            rw [← hTotal]
            symm
            calc
              _ = ((drain r rest).sum + nextCompletion (r :: rest)) -
                  ((elapsed - nextCompletion (r :: rest)) + nextCompletion (r :: rest)) := by
                    rw [tsub_add_cancel_of_le hComplete]
              _ = _ := add_tsub_add_eq_tsub_right _ _ _
          · rw [ite_eq_right hComplete]
            have hBound : elapsed / ((r :: rest).length : NNReal) ≤ r := by
              apply (div_le_iff₀ hCount).mpr
              have hLt := le_of_lt (lt_of_not_ge hComplete)
              simpa only [nextCompletion, head_cons, List.length_cons, mul_comm] using hLt
            have hEach : ∀ x ∈ r :: rest, elapsed / ((r :: rest).length : NNReal) ≤ x := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hBound
              · exact hBound.trans (hMin x hx)
            have hTotal := sum_drain_add (elapsed / ((r :: rest).length : NNReal)) (r :: rest) hEach
            have hCancel : ((r :: rest).length : NNReal) * (elapsed / ((r :: rest).length : NNReal)) = elapsed := by
              field_simp
            rw [hCancel] at hTotal
            rw [← hTotal]
            simp

theorem sum_serve (elapsed : NNReal) (state : State) (hOrder : state.Pairwise (· ≤ ·)) :
    (serve elapsed state).sum = state.sum - elapsed := sum_serveSteps _ _ _ le_rfl hOrder

theorem serveSteps_bound (fuel : ℕ) (elapsed upper : NNReal) (state : State)
    (h : ∀ r ∈ state, r ≤ upper) : ∀ r ∈ serveSteps fuel elapsed state, r ≤ upper := by
  induction fuel generalizing elapsed state with
  | zero => exact h
  | succ fuel ih =>
      unfold serveSteps
      split_ifs with hEmpty hComplete
      · simp
      · apply ih
        intro r hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact tsub_le_self.trans (h x (List.mem_of_mem_drop hx))
      · intro r hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        exact tsub_le_self.trans (h x hx)

theorem serve_bound (elapsed upper : NNReal) (state : State)
    (h : ∀ r ∈ state, r ≤ upper) : ∀ r ∈ serve elapsed state, r ≤ upper :=
  serveSteps_bound _ _ _ _ h

theorem serve_before_completion (elapsed : NNReal) (state : State)
    (h : elapsed < nextCompletion state) :
    serve elapsed state = drain (elapsed / (state.length : NNReal)) state := by
  cases state with
  | nil => simp [serve, drain, serveSteps]
  | cons r rest =>
      change (if (r :: rest).length = 0 then [] else
        if nextCompletion (r :: rest) ≤ elapsed then _ else _) = _
      rw [ite_eq_right (by simp), ite_eq_right (not_le.mpr h)]

theorem serve_zero {state : State} (h : ∀ r ∈ state, 0 < r) : serve 0 state = state := by
  cases state with
  | nil => rfl
  | cons r rest =>
      have hr := h r (by simp)
      have hc : 0 < nextCompletion (r :: rest) := by
        rw [nextCompletion, head_cons]
        exact mul_pos (by simp) hr
      rw [serve_before_completion 0 _ hc]
      simp [drain]

theorem arrive_ordered (elapsed : NNReal) {state : State} (hOrder : state.Pairwise (· ≤ ·))
    (hUnit : ∀ r ∈ state, r ≤ 1) : (arrive elapsed state).Pairwise (· ≤ ·) := by
  apply List.pairwise_append.mpr
  refine ⟨serve_ordered elapsed hOrder, by simp, ?_⟩
  intro r hr x hx
  have hx : x = 1 := by simpa using hx
  subst x
  exact serve_bound elapsed 1 state hUnit r hr
end ButterflyQueues.PSServiceDynamics