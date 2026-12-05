module
public import ButterflyQueues.FiniteListSpace
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Independence.InfinitePi

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSResidualStack

/-- Top of stack first. Entries are remaining service requirements. -/
abbrev State := List ℝ≥0

/-- Work-conserving service with no intervening arrivals. A completed top
job is removed and its unused service time is passed to the next job. -/
def serve (elapsed : ℝ≥0) : State → State
  | [] => []
  | residual :: rest => if residual ≤ elapsed then serve (elapsed - residual) rest
      else (residual - elapsed) :: rest

/-- Bounded unfolding used only to establish measurability of `serve`. -/
def serveSteps : ℕ → ℝ≥0 → State → State
  | 0, _, stack => stack
  | n + 1, elapsed, stack =>
      if stack.length = 0 then []
      else if stack[0]?.getD 0 ≤ elapsed then
        serveSteps n (elapsed - stack[0]?.getD 0) (stack.drop 1)
      else (stack[0]?.getD 0 - elapsed) :: stack.drop 1

theorem serveSteps_eq (n : ℕ) (elapsed : ℝ≥0) (stack : State) (hn : stack.length ≤ n) :
    serveSteps n elapsed stack = serve elapsed stack := by
  induction n generalizing elapsed stack with
  | zero => have : stack = [] := List.length_eq_zero_iff.mp (by omega); subst stack; rfl
  | succ n ih =>
    cases stack with
    | nil => rfl
    | cons residual rest =>
      simp only [serveSteps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte,
        List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero, serve]
      split_ifs with h
      · exact ih _ _ (by simpa using Nat.le_of_succ_le_succ hn)
      · rfl

theorem measurable_serveSteps (n : ℕ) :
    Measurable (fun pair : ℝ≥0 × State => serveSteps n pair.1 pair.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have hHead : Measurable (fun pair : ℝ≥0 × State => pair.2[0]?.getD 0) :=
      (FiniteListSpace.measurable_getD 0).comp measurable_snd
    have hTail : Measurable (fun pair : ℝ≥0 × State => pair.2.drop 1) :=
      (FiniteListSpace.measurable_drop 1).comp measurable_snd
    exact Measurable.ite
      (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_snd) measurable_const)
      measurable_const (Measurable.ite (measurableSet_le hHead measurable_fst)
        (ih.comp ((measurable_fst.sub hHead).prodMk hTail))
        (FiniteListSpace.measurable_cons.comp ((hHead.sub measurable_fst).prodMk hTail)))

theorem measurable_serve : Measurable (fun pair : ℝ≥0 × State => serve pair.1 pair.2) := by
  have h := FiniteListSpace.measurable_eval
    (fun pair : ℝ≥0 × State => fun n => serveSteps n pair.1 pair.2)
    measurable_serveSteps (fun pair => pair.2.length)
    (FiniteListSpace.measurable_length.comp measurable_snd)
  convert h using 1
  funext pair
  exact (serveSteps_eq _ _ _ le_rfl).symm

theorem length_serve_le (elapsed : ℝ≥0) (stack : State) :
    (serve elapsed stack).length ≤ stack.length := by
  induction stack generalizing elapsed with
  | nil => exact le_rfl
  | cons residual rest ih =>
    simp only [serve]
    split_ifs
    · exact (ih _).trans (by simp)
    · exact le_rfl

/-- In particular, the construction does not introduce idle service while
work is available. Its workload agrees with the usual reflected drift. -/
theorem sum_serve (elapsed : ℝ≥0) (stack : State) :
    (serve elapsed stack).sum = stack.sum - elapsed := by
  induction stack generalizing elapsed with
  | nil => simp [serve]
  | cons residual rest ih =>
    simp only [serve]
    split_ifs with h
    · rw [ih, List.sum_cons]
      calc
        rest.sum - (elapsed - residual) =
            (residual + rest.sum) - residual - (elapsed - residual) := by simp
        _ = _ := tsub_tsub_tsub_cancel_right h
    · simp only [List.sum_cons]
      exact tsub_add_eq_add_tsub (le_of_lt (lt_of_not_ge h))

/-- Splitting an arrival-free service interval does not change the state. -/
theorem serve_add (first second : ℝ≥0) (stack : State) :
    serve second (serve first stack) = serve (first + second) stack := by
  induction stack generalizing first second with
  | nil => rfl
  | cons residual rest ih =>
    by_cases hFirst : residual ≤ first
    · have hTotal : residual ≤ first + second := hFirst.trans le_self_add
      simp only [serve, hFirst, hTotal, ↓reduceIte]
      rw [ih, tsub_add_eq_add_tsub hFirst]
    · by_cases hSecond : residual - first ≤ second
      · have hTotal : residual ≤ first + second := by
          simpa only [add_comm] using (tsub_le_iff_right.mp hSecond)
        simp only [serve, hFirst, hSecond, hTotal, ↓reduceIte]
        congr 1
        have hRF : first ≤ residual := le_of_lt (lt_of_not_ge hFirst)
        calc
          second - (residual - first) =
              (first + second) - first - (residual - first) := by simp
          _ = _ := tsub_tsub_tsub_cancel_right hRF
      · have hTotal : ¬residual ≤ first + second := by
          intro h
          apply hSecond
          exact tsub_le_iff_right.mpr (by simpa only [add_comm] using h)
        simp only [serve, hFirst, hSecond, hTotal, ↓reduceIte]
        rw [tsub_tsub]

theorem serve_bound {bound : ℝ≥0} {stack : State} (h : ∀ r ∈ stack, r ≤ bound)
    (elapsed : ℝ≥0) : ∀ r ∈ serve elapsed stack, r ≤ bound := by
  induction stack generalizing elapsed with
  | nil => simp [serve]
  | cons residual rest ih =>
    simp only [serve]
    split_ifs
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) _
    · intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · subst r
        exact (tsub_le_self).trans (h residual (List.mem_cons_self ..))
      · exact h r (List.mem_cons_of_mem _ hr)

/-- Unit jobs are pushed on top; preempted jobs retain their residual work. -/
def arrive (elapsed : ℝ≥0) (stack : State) : State := 1 :: serve elapsed stack

theorem measurable_arrive : Measurable (fun pair : ℝ≥0 × State => arrive pair.1 pair.2) :=
  FiniteListSpace.measurable_cons.comp (measurable_const.prodMk measurable_serve)

/-- State immediately after a finite sequence of arrivals, starting from
an arbitrary finite stack. Gaps are nonnegative elapsed times. -/
def run (initial : State) (gaps : ℕ → ℝ≥0) : ℕ → State
  | 0 => initial
  | n + 1 => arrive (gaps n) (run initial gaps n)

theorem measurable_run (n : ℕ) :
    Measurable (fun pair : State × (ℕ → ℝ≥0) => run pair.1 pair.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact measurable_arrive.comp
      (((measurable_pi_apply n).comp measurable_snd).prodMk ih)

/-- Pathwise causality: only the already observed interarrival gaps matter. -/
theorem run_prefix {initial : State} {gaps other : ℕ → ℝ≥0} (n : ℕ)
    (h : ∀ i < n, gaps i = other i) : run initial gaps n = run initial other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem length_run_le (initial : State) (gaps : ℕ → ℝ≥0) (n : ℕ) :
    (run initial gaps n).length ≤ initial.length + n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h := length_serve_le (gaps n) (run initial gaps n)
    change (1 :: serve (gaps n) (run initial gaps n)).length ≤ _
    simp only [List.length_cons]
    omega

theorem sum_run_succ (initial : State) (gaps : ℕ → ℝ≥0) (n : ℕ) :
    (run initial gaps (n + 1)).sum = 1 + ((run initial gaps n).sum - gaps n) := by
  simp only [run, arrive, List.sum_cons, sum_serve]

theorem run_unit_bound {initial : State} (hInitial : ∀ r ∈ initial, r ≤ 1)
    (gaps : ℕ → ℝ≥0) (n : ℕ) : ∀ r ∈ run initial gaps n, r ≤ 1 := by
  induction n with
  | zero => exact hInitial
  | succ n ih =>
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · subst r; exact le_rfl
    · exact serve_bound ih (gaps n) r hr

/-- Convert absolute epochs to the causal interarrival gaps. -/
def arrivalGaps (start : ℝ) (arrivals : ℕ → ℝ) (i : ℕ) : ℝ≥0 :=
  Real.toNNReal (arrivals i - if i = 0 then start else arrivals (i - 1))

theorem measurable_arrivalGaps (start : ℝ) : Measurable (arrivalGaps start) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    exact measurable_real_toNNReal.comp ((measurable_pi_apply 0).sub measurable_const)
  · change Measurable (fun arrivals : ℕ → ℝ => Real.toNNReal (arrivals i - if i = 0 then start else arrivals (i - 1)))
    simp only [hi, ↓reduceIte]
    exact measurable_real_toNNReal.comp ((measurable_pi_apply i).sub (measurable_pi_apply (i - 1)))

/-- After the first `n` arrivals and before the next, this is the actual
remaining-service stack at time `time`. Applications supply the epoch order. -/
def stateAt (start : ℝ) (initial : State) (arrivals : ℕ → ℝ) (n : ℕ) (time : ℝ) : State :=
  serve (Real.toNNReal (time - if n = 0 then start else arrivals (n - 1)))
    (run initial (arrivalGaps start arrivals) n)

theorem measurable_stateAt (start : ℝ) (initial : State) (n : ℕ) :
    Measurable (fun pair : (ℕ → ℝ) × ℝ => stateAt start initial pair.1 n pair.2) := by
  have hLast : Measurable (fun arrivals : ℕ → ℝ => if n = 0 then start else arrivals (n - 1)) := by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact measurable_const
    · simpa only [hn, ↓reduceIte] using (measurable_pi_apply (n - 1) : Measurable (fun arrivals : ℕ → ℝ => arrivals (n - 1)))
  have hRun : Measurable (fun arrivals : ℕ → ℝ => run initial (arrivalGaps start arrivals) n) :=
    (measurable_run n).comp (measurable_const.prodMk (measurable_arrivalGaps start))
  exact measurable_serve.comp
    ((measurable_real_toNNReal.comp (measurable_snd.sub (hLast.comp measurable_fst))).prodMk
      (hRun.comp measurable_fst))

theorem stateAt_prefix (start : ℝ) (initial : State) {arrivals other : ℕ → ℝ}
    (n : ℕ) (time : ℝ) (h : ∀ i < n, arrivals i = other i) :
    stateAt start initial arrivals n time = stateAt start initial other n time := by
  have hRun : run initial (arrivalGaps start arrivals) n = run initial (arrivalGaps start other) n := by
    apply run_prefix
    intro i hi
    unfold arrivalGaps
    rw [h i hi]
    by_cases hZero : i = 0
    · simp only [hZero, ↓reduceIte]
    · simp only [hZero, ↓reduceIte]
      rw [h (i - 1) (by omega)]
  unfold stateAt
  rw [hRun]
  by_cases hZero : n = 0
  · simp only [hZero, ↓reduceIte]
  · simp only [hZero, ↓reduceIte]
    rw [h (n - 1) (by omega)]

/-- A finite causal LCFS state is independent of all as-yet unused iid
interarrival gaps, not just of the next gap. The initial stack is arbitrary. -/
theorem run_independent_tail (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (initial : State) (n : ℕ) :
    IndepFun (fun gaps : ℕ → ℝ≥0 => run initial gaps n)
      (fun gaps : ℕ → ℝ≥0 => fun k : ℕ => gaps (n + k))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let past : Set ℕ := {i | i < n}
  let future : Set ℕ := {i | n ≤ i}
  have hDisjoint : Disjoint past future := Set.disjoint_left.mpr (by intro i hi hj; exact Nat.not_le_of_gt hi hj)
  have hAll : iIndepFun (fun i : ℕ => fun gaps : ℕ → ℝ≥0 => gaps i)
      (Measure.infinitePi (fun _ : ℕ => μ)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hBlocks := hAll.indepFun_set past future hDisjoint (fun i => measurable_pi_apply i)
  let extend (values : past → ℝ≥0) (i : ℕ) : ℝ≥0 := if h : i < n then values ⟨i, h⟩ else 0
  have hExtend : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < n
    · exact (by simpa only [extend, hi, ↓reduceDIte] using (measurable_pi_apply (⟨i, hi⟩ : past)))
    · simpa only [extend, hi, ↓reduceDIte] using (measurable_const : Measurable (fun _ : past → ℝ≥0 => (0 : ℝ≥0)))
  have hRun : Measurable (fun values : past → ℝ≥0 => run initial (extend values) n) :=
    (measurable_run n).comp (measurable_const.prodMk hExtend)
  have hTail : Measurable (fun values : future → ℝ≥0 => fun k : ℕ => values ⟨n + k, Nat.le_add_right n k⟩) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply _)
  apply (hBlocks.comp hRun hTail).congr
  · exact Filter.Eventually.of_forall (fun gaps => run_prefix n (fun i hi => by simp [extend, hi]))
  · exact Filter.Eventually.of_forall (fun _ => rfl)

end ButterflyQueues.LCFSResidualStack
