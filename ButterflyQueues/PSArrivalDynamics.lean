module
public import ButterflyQueues.PSPhysicalTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSArrivalDynamics
open PSServiceDynamics
open PSRegularTrace (UnitBound)

def run (initial : State) (gaps : ℕ → NNReal) : ℕ → State
  | 0 => initial
  | n + 1 => arrive (gaps n) (run initial gaps n)

theorem measurable_run (n : ℕ) : Measurable (fun data : State × (ℕ → NNReal) => run data.1 data.2 n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih => exact measurable_arrive.comp (((measurable_pi_apply n).comp measurable_snd).prodMk ih)

theorem run_unit_bound {initial : State} (hUnit : UnitBound initial) (gaps : ℕ → NNReal) (n : ℕ) :
    UnitBound (run initial gaps n) := by
  induction n with
  | zero => exact hUnit
  | succ n ih =>
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact serve_bound (gaps n) 1 _ ih r hr
      · have : r = 1 := by simpa using hr
        exact this.le

theorem run_ordered {initial : State} (hOrder : initial.Pairwise (· ≤ ·)) (hUnit : UnitBound initial)
    (gaps : ℕ → NNReal) (n : ℕ) : (run initial gaps n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => exact hOrder
  | succ n ih => exact arrive_ordered _ ih (run_unit_bound hUnit gaps n)

theorem run_prefix (initial : State) (n : ℕ) {gaps other : ℕ → NNReal}
    (h : ∀ i < n, gaps i = other i) : run initial gaps n = run initial other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [run]
      rw [h n (by omega), ih (fun i hi => h i (by omega))]

theorem workload_succ (initial : State) (hOrder : initial.Pairwise (· ≤ ·)) (hUnit : UnitBound initial)
    (gaps : ℕ → NNReal) (n : ℕ) :
    (run initial gaps (n + 1)).sum = (run initial gaps n).sum - gaps n + 1 := by
  rw [run, arrive, List.sum_append, List.sum_singleton, sum_serve _ _ (run_ordered hOrder hUnit gaps n)]

/-- Every finite source-driven PS run has an actual reversible PS trace. -/
theorem run_trace (initial : State) (hOrder : initial.Pairwise (· ≤ ·)) (hUnit : UnitBound initial)
    (gaps : ℕ → NNReal) (n : ℕ) :
    ∃ actions : List LCFSStackReversal.Action,
      PSRegularTrace.Evolution initial actions (run initial gaps n) ∧
      PSRegularTrace.Evolution (PSRegularTrace.flip (run initial gaps n))
        (LCFSStackReversal.reverseActions actions) (PSRegularTrace.flip initial) := by
  have hForward : ∃ actions : List LCFSStackReversal.Action,
      PSRegularTrace.Evolution initial actions (run initial gaps n) := by
    induction n with
    | zero => exact ⟨[], PSRegularTrace.Evolution.nil initial⟩
    | succ n ih =>
        obtain ⟨actions, hActions⟩ := ih
        obtain ⟨next, hNext, _⟩ := PSPhysicalTrace.serve_trace (run initial gaps n)
          (run_ordered hOrder hUnit gaps n) (run_unit_bound hUnit gaps n) (gaps n)
        exact ⟨actions ++ next ++ [.arrival],
          (hActions.append hNext).append (PSRegularTrace.Evolution.cons
            (PSRegularTrace.Step.arrival _) (PSRegularTrace.Evolution.nil _))⟩
  obtain ⟨actions, hActions⟩ := hForward
  exact ⟨actions, hActions, hActions.reversed⟩

/-- Independence of the entire unused input tail follows from finite
causality and the iid product law, rather than being a queue hypothesis. -/
theorem run_independent_tail (μ : Measure NNReal) [IsProbabilityMeasure μ]
    (initial : State) (n : ℕ) :
    IndepFun (fun gaps : ℕ → NNReal => run initial gaps n)
      (fun gaps : ℕ → NNReal => fun k : ℕ => gaps (n + k))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  let past : Set ℕ := {i | i < n}
  let future : Set ℕ := {i | n ≤ i}
  have hDisjoint : Disjoint past future := Set.disjoint_left.mpr (by intro i hi hj; exact Nat.not_le_of_gt hi hj)
  have hAll : iIndepFun (fun i : ℕ => fun gaps : ℕ → NNReal => gaps i)
      (Measure.infinitePi (fun _ : ℕ => μ)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hBlocks := hAll.indepFun_set past future hDisjoint (fun i => measurable_pi_apply i)
  let extend (values : past → NNReal) (i : ℕ) : NNReal := if h : i < n then values ⟨i, h⟩ else 0
  have hExtend : Measurable extend := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < n
    · exact (by simpa only [extend, hi, ↓reduceDIte] using (measurable_pi_apply (⟨i, hi⟩ : past)))
    · simpa only [extend, hi, ↓reduceDIte] using (measurable_const : Measurable (fun _ : past → NNReal => (0 : NNReal)))
  have hRun : Measurable (fun values : past → NNReal => run initial (extend values) n) :=
    (measurable_run n).comp (measurable_const.prodMk hExtend)
  have hTail : Measurable (fun values : future → NNReal => fun k : ℕ => values ⟨n + k, Nat.le_add_right n k⟩) :=
    measurable_pi_iff.mpr (fun k => measurable_pi_apply _)
  apply (hBlocks.comp hRun hTail).congr
  · exact Filter.Eventually.of_forall (fun gaps => run_prefix initial n (fun i hi => by simp [extend, hi]))
  · exact Filter.Eventually.of_forall (fun _ => rfl)
end ButterflyQueues.PSArrivalDynamics