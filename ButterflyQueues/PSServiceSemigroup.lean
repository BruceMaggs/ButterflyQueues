module
public import ButterflyQueues.PSServiceDynamics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSServiceDynamics

@[simp] theorem drain_cons (a r : NNReal) (rest : State) : drain a (r :: rest) = (r - a) :: drain a rest := rfl

theorem drain_drain (a b : NNReal) (state : State) : drain b (drain a state) = drain (a + b) state := by
  simp only [drain, List.map_map]
  apply List.map_congr_left
  intro r _
  exact tsub_tsub r a b

theorem serve_cons (h r : NNReal) (rest : State) :
    serve h (r :: rest) = if nextCompletion (r :: rest) ≤ h then
      serve (h - nextCompletion (r :: rest)) (drain r rest)
    else drain (h / ((r :: rest).length : NNReal)) (r :: rest) := by
  simp only [serve, List.length_cons, serveSteps, List.drop_succ_cons, List.drop_zero,
    head_cons, length_drain, Nat.succ_ne_zero, ↓reduceIte]

theorem completion_drain (h r : NNReal) (rest : State)
    (hh : h ≤ nextCompletion (r :: rest)) :
    nextCompletion (drain (h / ((r :: rest).length : NNReal)) (r :: rest)) + h = nextCompletion (r :: rest) := by
  let n : NNReal := ((r :: rest).length : NNReal)
  have hn : n ≠ 0 := by simp [n]
  have hCancel : n * (h / n) = h := by field_simp
  simp only [drain_cons, nextCompletion, head_cons, List.length_cons, length_drain]
  change n * (r - h / n) + h = n * r
  change h ≤ n * r at hh
  rw [mul_tsub, hCancel, tsub_add_cancel_of_le hh]

/-- Splitting a no-arrival interval does not change the actual PS state. -/
theorem serve_add_aux (fuel : ℕ) (state : State) (hFuel : state.length ≤ fuel)
    (hOrder : state.Pairwise (· ≤ ·)) (first second : NNReal) :
    serve second (serve first state) = serve (first + second) state := by
  induction fuel generalizing state first second with
  | zero =>
      have hs : state = [] := List.length_eq_zero_iff.mp (by omega)
      subst state
      simp
  | succ fuel ih =>
      cases state with
      | nil => simp
      | cons r rest =>
          let cost := nextCompletion (r :: rest)
          have hTailFuel : (drain r rest).length ≤ fuel := by simp_all
          have hTailOrder := drain_ordered r (List.pairwise_cons.mp hOrder).2
          by_cases hDone : cost ≤ first
          · have hTotal : cost ≤ first + second := hDone.trans le_self_add
            have hFirst : serve first (r :: rest) = serve (first - cost) (drain r rest) := by rw [serve_cons, ite_eq_left hDone]
            have hWhole : serve (first + second) (r :: rest) = serve (first + second - cost) (drain r rest) := by
              rw [serve_cons, ite_eq_left hTotal]
            rw [hFirst, hWhole, ih _ hTailFuel hTailOrder]
            congr 1
            exact tsub_add_eq_add_tsub hDone
          · have hFirstLt : first < cost := lt_of_not_ge hDone
            let a : NNReal := first / ((r :: rest).length : NNReal)
            have hFirst : serve first (r :: rest) = (r - a) :: drain a rest := by
              rw [serve_cons, ite_eq_right hDone]
              rfl
            have hClock := completion_drain first r rest hFirstLt.le
            change nextCompletion ((r - a) :: drain a rest) + first = cost at hClock
            by_cases hNext : nextCompletion ((r - a) :: drain a rest) ≤ second
            · have hTotal : cost ≤ first + second :=                 by
                  rw [← hClock]
                  calc
                    _ ≤ second + first := add_le_add hNext le_rfl
                    _ = _ := add_comm _ _
              have hABound : a ≤ r := by
                apply (div_le_iff₀ (show (0 : NNReal) < ((r :: rest).length : NNReal) by simp)).mpr
                exact hFirstLt.le.trans_eq (by dsimp [cost]; simp only [nextCompletion, head_cons, List.length_cons, mul_comm])
              have hTail : drain (r - a) (drain a rest) = drain r rest := by
                rw [drain_drain, add_tsub_cancel_of_le hABound]
              rw [hFirst, serve_cons, ite_eq_left hNext, hTail, serve_cons, ite_eq_left hTotal]
              congr 1
              apply NNReal.coe_injective
              rw [NNReal.coe_sub hNext, NNReal.coe_sub hTotal, NNReal.coe_add]
              have hc := congrArg (fun x : NNReal => (x : ℝ)) hClock
              simp only [NNReal.coe_add] at hc
              linarith
            · have hTotal : ¬ cost ≤ first + second := by
                intro hBad
                apply hNext
                rw [← hClock] at hBad
                exact le_of_add_le_add_right (hBad.trans_eq (add_comm _ _))
              have hLength : (((r - a) :: drain a rest).length : NNReal) = ((r :: rest).length : NNReal) := by simp
              rw [hFirst, serve_cons, ite_eq_right hNext, hLength, ← drain_cons, drain_drain,
                serve_cons, ite_eq_right hTotal]
              congr 1
              dsimp [a]
              rw [add_div]

theorem serve_add (state : State) (hOrder : state.Pairwise (· ≤ ·)) (first second : NNReal) :
    serve second (serve first state) = serve (first + second) state :=
  serve_add_aux _ _ le_rfl hOrder first second
end ButterflyQueues.PSServiceDynamics