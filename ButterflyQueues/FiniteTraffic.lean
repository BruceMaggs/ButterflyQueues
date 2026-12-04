module
public import ButterflyQueues.RandomInitialQueue
public import ButterflyQueues.QueueStateCoupling
public import ButterflyQueues.RoutingInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ButterflyQueues.FiniteTraffic
open Butterfly TailCoupling

/-- Only the first `count` coordinates represent packets. -/
abbrev Stream := ℕ × (ℕ → ℝ)

def tail (a : Stream) : Stream := (a.1 - 1, fun n => a.2 (n + 1))

noncomputable def mergeTime (a b : Stream) : ℕ → ℝ
  | 0 => if a.1 = 0 then b.2 0 else if b.1 = 0 then a.2 0 else min (a.2 0) (b.2 0)
  | n + 1 => if a.1 = 0 then b.2 (n + 1) else if b.1 = 0 then a.2 (n + 1)
      else if a.2 0 ≤ b.2 0 then mergeTime (tail a) b n else mergeTime a (tail b) n

noncomputable def merge (a b : Stream) : Stream := (a.1 + b.1, mergeTime a b)

noncomputable def select (a : Stream) (marks : ℕ → Bool) (port : Bool) : Stream :=
  (Nat.count (fun k => marks k = port) a.1,
    fun n => a.2 (Nat.nth (fun k => marks k = port) n))

noncomputable def serve (initial : InitialQueue) (a : Stream) : Stream :=
  (initial.past.length + a.1, output initial a.2)

noncomputable def workload (initial : InitialQueue) (a : Stream) (t : ℝ) : ℝ≥0∞ :=
  max (ENNReal.ofReal (initial.clearance - t))
    (⨆ n : ℕ, if n < a.1 ∧ a.2 n ≤ t then
      ENNReal.ofReal (FifoInitialState.departure a.2 initial.clearance n - t) else 0)

theorem workload_eventually_zero (initial : InitialQueue) (a : Stream) :
    ∀ᶠ t : ℝ in atTop, workload initial a t = 0 := by
  filter_upwards [eventually_ge_atTop
    (max initial.clearance (prefixBound (FifoInitialState.departure a.2 initial.clearance) a.1))]
    with t ht
  apply le_antisymm _ (by positivity)
  apply max_le
  · apply le_of_eq
    apply ENNReal.ofReal_eq_zero.mpr
    exact sub_nonpos.mpr ((le_max_left _ _).trans ht)
  · apply iSup_le
    intro n
    split_ifs with hn
    · apply le_of_eq
      apply ENNReal.ofReal_eq_zero.mpr
      have h := le_prefixBound (FifoInitialState.departure a.2 initial.clearance) a.1 n hn.1
      linarith [le_max_right initial.clearance
        (prefixBound (FifoInitialState.departure a.2 initial.clearance) a.1)]
    · exact le_rfl

theorem measurable_tail : Measurable tail := by
  change Measurable (fun a : Stream => (a.1 - 1, fun n : ℕ => a.2 (n + 1)))
  have hCount : Measurable (fun a : Stream => a.1 - 1) :=
    (measurable_of_countable (fun n : ℕ => n - 1)).comp measurable_fst
  have hTime : Measurable (fun a : Stream => fun n : ℕ => a.2 (n + 1)) :=
    measurable_pi_iff.mpr (fun n => (measurable_pi_apply (n + 1)).comp measurable_snd)
  exact hCount.prodMk hTime

theorem measurable_mergeTime (n : ℕ) :
    Measurable (fun pair : Stream × Stream => mergeTime pair.1 pair.2 n) := by
  induction n with
  | zero =>
      exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
        ((measurable_pi_apply 0).comp measurable_snd.snd)
        (Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
          ((measurable_pi_apply 0).comp measurable_fst.snd)
          (((measurable_pi_apply 0).comp measurable_fst.snd).min
            ((measurable_pi_apply 0).comp measurable_snd.snd)))
  | succ n ih =>
      exact Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
        ((measurable_pi_apply (n + 1)).comp measurable_snd.snd)
        (Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
          ((measurable_pi_apply (n + 1)).comp measurable_fst.snd)
          (Measurable.ite (measurableSet_le
            ((measurable_pi_apply 0).comp measurable_fst.snd)
            ((measurable_pi_apply 0).comp measurable_snd.snd))
            (ih.comp ((measurable_tail.comp measurable_fst).prodMk measurable_snd))
            (ih.comp (measurable_fst.prodMk (measurable_tail.comp measurable_snd)))))

theorem measurable_merge : Measurable (fun pair : Stream × Stream => merge pair.1 pair.2) :=
  (measurable_fst.fst.add measurable_snd.fst).prodMk
    (measurable_pi_iff.mpr measurable_mergeTime)

theorem measurable_count (marks : (ℕ → Bool)) (port : Bool) :
    Measurable (fun n => Nat.count (fun k => marks k = port) n) := measurable_of_countable _

theorem measurable_select (port : Bool) :
    Measurable (fun pair : Stream × (ℕ → Bool) => select pair.1 pair.2 port) := by
  classical
  have hCount (k : ℕ) : Measurable (fun m : ℕ → Bool => Nat.count (fun j => m j = port) k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
        convert ih.add
          (Measurable.ite (p := fun m : ℕ → Bool => m k = port)
            (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
            (show Measurable (fun _ : ℕ → Bool => (1 : ℕ)) from measurable_const)
            (show Measurable (fun _ : ℕ → Bool => (0 : ℕ)) from measurable_const)) using 1
        funext m
        simp only [Nat.count_succ, Set.mem_singleton_iff, Pi.add_apply]
        all_goals infer_instance
  have hEval : Measurable (fun pair : ℕ × (ℕ → Bool) =>
      Nat.count (fun j => pair.2 j = port) pair.1) :=
    measurable_from_prod_countable_right hCount
  refine (hEval.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk ?_
  apply measurable_pi_iff.mpr
  intro n
  exact TailCoupling.measurable_select (fun pair : Stream × (ℕ → Bool) => pair.1.2)
    (fun pair => pair.2) (fun k => (measurable_pi_apply k).comp measurable_fst.snd)
    (fun k => (measurable_pi_apply k).comp measurable_snd) port n

theorem measurable_serve :
    Measurable (fun pair : InitialQueue × Stream => serve pair.1 pair.2) :=
  ((InitialQueue.measurable_length.comp measurable_fst).add measurable_snd.fst).prodMk
    (measurable_pi_iff.mpr (fun n => measurable_random_output _ measurable_fst _
      (fun k => (measurable_pi_apply k).comp measurable_snd.snd) n))

theorem measurable_workload (t : ℝ) :
    Measurable (fun pair : InitialQueue × Stream => workload pair.1 pair.2 t) := by
  apply Measurable.max
  · exact (InitialQueue.measurable_clearance.comp measurable_fst).sub_const t |>.ennreal_ofReal
  · apply Measurable.iSup
    intro n
    exact Measurable.ite
      ((measurableSet_lt measurable_const measurable_snd.fst).inter
        (measurableSet_le ((measurable_pi_apply n).comp measurable_snd.snd) measurable_const))
      ((FifoInitialState.measurable_departure _ _
        (fun k => (measurable_pi_apply k).comp measurable_snd.snd)
        (InitialQueue.measurable_clearance.comp measurable_fst) n).sub_const t).ennreal_ofReal
      measurable_const

abbrev Configuration (d : ℕ) := Fin d → InitialLayer d
abbrev Routing (d : ℕ) := Fin d → Address d → ℕ → Bool

def initialAt {d : ℕ} (initial : Configuration d) (level : ℕ) : InitialLayer d :=
  if h : level < d then initial ⟨level, h⟩ else fun _ _ => InitialQueue.empty

def marksAt {d : ℕ} (routing : Routing d) (level : ℕ) (v : Address d) : ℕ → Bool :=
  if h : level < d then routing ⟨level, h⟩ v else fun _ => false

def predecessor {d : ℕ} (level : ℕ) (v : Address d) : Address d :=
  if h : level < d then flipBit ⟨level, h⟩ v else v

noncomputable def inputs {d : ℕ} (initial : Configuration d) (routing : Routing d) :
    ℕ → Address d → Stream
  | 0, _ => (0, fun _ => 0)
  | level + 1, v => merge
      (serve (initialAt initial level v false)
        (select (inputs initial routing level v) (marksAt routing level v) false))
      (serve (initialAt initial level (predecessor level v) true)
        (select (inputs initial routing level (predecessor level v))
          (marksAt routing level (predecessor level v)) true))

noncomputable def snapshot {d : ℕ} (t : ℝ) (data : Configuration d × Routing d) : Arc d → ℝ :=
  fun arc => (workload (data.1 arc.1 arc.2.1 arc.2.2)
    (select (inputs data.1 data.2 arc.1 arc.2.1) (data.2 arc.1 arc.2.1) arc.2.2) t).toReal

theorem snapshot_eventually_zero {d : ℕ} (data : Configuration d × Routing d) :
    ∀ᶠ t : ℝ in atTop, snapshot t data = 0 := by
  have h : ∀ arc : Arc d, ∀ᶠ t : ℝ in atTop,
      workload (data.1 arc.1 arc.2.1 arc.2.2)
        (select (inputs data.1 data.2 arc.1 arc.2.1) (data.2 arc.1 arc.2.1) arc.2.2) t = 0 :=
    fun _ => workload_eventually_zero _ _
  filter_upwards [Filter.eventually_all.mpr h] with t ht
  funext arc
  exact congrArg ENNReal.toReal (ht arc)

theorem measurable_initialAt {d : ℕ} (level : ℕ) (v : Address d) (port : Bool) :
    Measurable (fun initial : Configuration d => initialAt initial level v port) := by
  unfold initialAt
  split_ifs
  · exact (measurable_pi_apply port).comp ((measurable_pi_apply v).comp (measurable_pi_apply _))
  · exact measurable_const

theorem measurable_marksAt {d : ℕ} (level : ℕ) (v : Address d) :
    Measurable (fun routing : Routing d => marksAt routing level v) := by
  unfold marksAt
  split_ifs
  · exact (measurable_pi_apply v).comp (measurable_pi_apply _)
  · exact measurable_const

theorem measurable_inputs {d : ℕ} (level : ℕ) (v : Address d) :
    Measurable (fun data : Configuration d × Routing d => inputs data.1 data.2 level v) := by
  induction level generalizing v with
  | zero => exact measurable_const
  | succ level ih =>
      have hOut (w : Address d) (port : Bool) : Measurable (fun data : Configuration d × Routing d =>
          serve (initialAt data.1 level w port)
            (select (inputs data.1 data.2 level w) (marksAt data.2 level w) port)) :=
        measurable_serve.comp (((measurable_initialAt level w port).comp measurable_fst).prodMk
          ((measurable_select port).comp ((ih w).prodMk
            ((measurable_marksAt level w).comp measurable_snd))))
      exact measurable_merge.comp ((hOut v false).prodMk (hOut (predecessor level v) true))

theorem measurable_snapshot {d : ℕ} (t : ℝ) : Measurable (@snapshot d t) := by
  apply measurable_pi_iff.mpr
  intro arc
  have hInitial : Measurable (fun data : Configuration d × Routing d =>
      data.1 arc.1 arc.2.1 arc.2.2) :=
    (measurable_pi_apply arc.2.2).comp ((measurable_pi_apply arc.2.1).comp
      ((measurable_pi_apply arc.1).comp measurable_fst))
  have hMarks : Measurable (fun data : Configuration d × Routing d => data.2 arc.1 arc.2.1) :=
    (measurable_pi_apply arc.2.1).comp ((measurable_pi_apply arc.1).comp measurable_snd)
  exact ((measurable_workload t).comp (hInitial.prodMk
    ((measurable_select arc.2.2).comp ((measurable_inputs arc.1 arc.2.1).prodMk hMarks)))).ennreal_toReal

/-- Zero-input stability holds for every joint law of finite initial queues
and routing marks; independence and moment bounds are unnecessary here. -/
theorem continuous_tendstoInDistribution (d : ℕ)
    (μ : Measure (Configuration d × Routing d)) [IsProbabilityMeasure μ] :
    TendstoInDistribution (fun t : ℝ => @snapshot d t) atTop
      (fun _ : Configuration d × Routing d => (0 : Arc d → ℝ)) (fun _ => μ) μ := by
  refine ⟨fun t => (measurable_snapshot t).aemeasurable, measurable_const.aemeasurable, ?_⟩
  apply Filter.tendsto_of_seq_tendsto
  intro time hTime
  have h := TailCoupling.tendstoInDistribution_of_stationary_coupling
    (μ := μ) (fun n => @snapshot d (time n)) (fun _ _ => (0 : Arc d → ℝ))
    (fun _ => (0 : Arc d → ℝ)) (fun n => measurable_snapshot (time n))
    (fun _ => measurable_const) (fun _ => IdentDistrib.refl measurable_const.aemeasurable) ?_
  · exact h.tendsto
  · exact Eventually.of_forall (fun data => hTime.eventually (snapshot_eventually_zero data))

theorem zero_dimension_snapshot (t : ℝ) (data : Configuration 0 × Routing 0) : snapshot t data = 0 := by
  funext arc
  exact Fin.elim0 arc.1

end ButterflyQueues.FiniteTraffic
