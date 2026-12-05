module
public import ButterflyQueues.FlatNetworkRouting
public import ButterflyQueues.QueueStateCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.AdaptiveQueueStateLaw
open Butterfly TailCoupling NestedRoutingLaw
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

/-- Actual coupled workload observations at every already revealed
service level. Keeping the whole vector retains cross-level dependence. -/
def state (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (side : Bool) (t : ℝ) : (n : ℕ) → History Ω (Address d) n → Fin n → Address d → Bool → ENNReal
  | 0, _, s => Fin.elim0 s
  | n + 1, history, s => Fin.lastCases
      (fun v port => if hn : n < d then
        let x := AdaptiveNetworkRouting.inputs first second external n history.1
        if side then queueWorkload
          (fun k => x.2 v (Nat.nth (fun j => coupledMarks (x.1 v) (x.2 v) (history.2 v) j = port) k))
          (second ⟨n, hn⟩ v port).clearance t
        else queueWorkload
          (fun k => x.1 v (Nat.nth (fun j : ℕ => history.2 v (j : ℤ) = port) k))
          (first ⟨n, hn⟩ v port).clearance t
        else 0)
      (state first second external side t n history.1) s

theorem state_transform (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (t : ℝ) (n : ℕ) (history : History Ω (Address d) n) :
    state second second (fun source => ((external source).2, (external source).2)) false t n
        (transform (AdaptiveNetworkRouting.offset first second external) n history) =
      state first second external true t n history := by
  induction n with
  | zero => funext s; exact Fin.elim0 s
  | succ n ih =>
    funext s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · simp only [state, transform, Fin.lastCases_last]
      by_cases hn : n < d
      · simp only [dite_eq_left hn, Bool.false_eq_true, ite_false, ite_true]
        rw [← FlatNetworkRouting.left_inputs_eq second second
          (fun source => ((external source).2, (external source).2)) n,
          AdaptiveNetworkRouting.right_inputs_eq first second external n]
        simp only [AdaptiveNetworkRouting.offset, AdaptiveNetworkRouting.shifted_natural]
      · simp only [dite_eq_right hn]
    · simpa only [state, transform, Fin.lastCases_castSucc] using congrFun (ih history.1) j

theorem measurable_left_state (initial : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) (t : ℝ) (n : ℕ) :
    ∀ s v port, Measurable (fun history => state initial initial external false t n history s v port) := by
  induction n with
  | zero => intro s; exact Fin.elim0 s
  | succ n ih =>
    intro s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · intro v port
      simp only [state, Fin.lastCases_last, Bool.false_eq_true, ite_false]
      change Measurable (fun history : History Ω (Address d) n × Marks d => if hn : n < d then
        queueWorkload
          (fun k => (AdaptiveNetworkRouting.inputs initial initial external n history.1).1 v
            (Nat.nth (fun j : ℕ => history.2 v (j : ℤ) = port) k))
          (initial ⟨n, hn⟩ v port).clearance t else 0)
      by_cases hn : n < d
      · simp only [dite_eq_left hn]
        apply measurable_queueWorkload _ _ t _ measurable_const
        intro k
        exact measurable_select _ _
          (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp
            (measurable_fst.comp ((AdaptiveNetworkRouting.measurable_inputs initial initial external hExternal n).comp
              measurable_fst))))
          (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) port k
      · simpa only [dite_eq_right hn] using (measurable_const : Measurable (fun _ : History Ω (Address d) n × Marks d => (0 : ENNReal)))
    · intro v port
      simp only [state, Fin.lastCases_castSucc]
      change Measurable (fun history : History Ω (Address d) n × Marks d =>
        state initial initial external false t n history.1 j v port)
      exact (ih j v port).comp measurable_fst

/-- Whole queue-state vectors, not merely departure times or separate
marginals, have the ordinary FIFO law after routing alignment. -/
theorem state_law (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) (t : ℝ) (n : ℕ) :
    (law μ p n).map (state first second external true t n) =
      (law μ p n).map
        (state second second (fun source => ((external source).2, (external source).2)) false t n) := by
  have hRef : Measurable (fun source => ((external source).2, (external source).2)) :=
    (measurable_snd.comp hExternal).prodMk (measurable_snd.comp hExternal)
  have hm : Measurable
      (state second second (fun source => ((external source).2, (external source).2)) false t n) :=
    measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun port =>
      measurable_left_state second _ hRef t n s v port)))
  have hEq : state first second external true t n =
      state second second (fun source => ((external source).2, (external source).2)) false t n ∘
        transform (AdaptiveNetworkRouting.offset first second external) n := by
    funext history
    exact (state_transform first second external t n history).symm
  rw [hEq, ← Measure.map_map hm (AdaptiveNetworkRouting.history_preserving μ p first second external hExternal n).measurable,
    (AdaptiveNetworkRouting.history_preserving μ p first second external hExternal n).map_eq]
theorem state_fromArray (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (side : Bool) (t : ℝ) (source : Ω) (marks : Fin d → TailCoupling.Marks d)
    (n : ℕ) (hn : n ≤ d) : ∀ s : Fin n, ∀ v port,
    state first second external side t n (FlatNetworkRouting.fromArray source marks n hn) s v port =
      networkWorkload d first second marks (external source) side t
        (⟨s.val, Nat.lt_of_lt_of_le s.isLt hn⟩, (v, port)) := by
  induction n with
  | zero => intro s; exact Fin.elim0 s
  | succ n ih =>
    intro s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · intro v port
      simp only [state, FlatNetworkRouting.fromArray, Fin.lastCases_last,
        dite_eq_left (show n < d by omega)]
      rw [FlatNetworkRouting.inputs_fromArray]
      rfl
    · intro v port
      simpa only [state, FlatNetworkRouting.fromArray, Fin.lastCases_castSucc, Fin.coe_castSucc] using
        ih (show n ≤ d by omega) j v port

def trajectory (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (side : Bool) (pair : Ω × (Fin d → TailCoupling.Marks d)) (t : ℝ) (s : Fin d) (v : Address d) (port : Bool) : ENNReal :=
  networkWorkload d first second pair.2 (external pair.1) side t (s, (v, port))

theorem history_trajectory (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (side : Bool) (pair : Ω × (Fin d → TailCoupling.Marks d)) (t : ℝ) :
    state first second external side t d
        ((NestedRoutingCoordinates.flatten Ω (Address d) d).symm pair) =
      trajectory first second external side pair t := by
  rw [← FlatNetworkRouting.fromArray_full]
  funext s v port
  exact state_fromArray first second external side t pair.1 pair.2 d le_rfl s v port

theorem measurable_trajectory_left (initial : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) : Measurable (trajectory initial initial external false) := by
  have hm : Measurable (fun pair : Ω × (Fin d → TailCoupling.Marks d) => fun t : ℝ =>
      state initial initial external false t d ((NestedRoutingCoordinates.flatten Ω (Address d) d).symm pair)) :=
    measurable_pi_iff.mpr (fun t => (measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr (fun v =>
      measurable_pi_iff.mpr (fun port => measurable_left_state initial external hExternal t d s v port)))).comp
        (NestedRoutingCoordinates.flatten Ω (Address d) d).symm.measurable)
  convert hm using 1
  funext pair t
  exact (history_trajectory initial initial external false pair t).symm

/-- The full real-time queue-workload path law of the actual aligned
right network equals the ordinary FIFO path law on reference inputs. -/
theorem trajectory_law (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) :
    (μ.prod (RatedButterfly.routingLaw d p)).map (trajectory first second external true) =
      (μ.prod (RatedButterfly.routingLaw d p)).map
        (trajectory second second (fun source => ((external source).2, (external source).2)) false) := by
  let ref (source : Ω) := ((external source).2, (external source).2)
  let observe (pair : Ω × (Fin d → TailCoupling.Marks d)) :=
    fun t : ℝ => state second second ref false t d
      ((NestedRoutingCoordinates.flatten Ω (Address d) d).symm pair)
  have hRef : Measurable ref := (measurable_snd.comp hExternal).prodMk (measurable_snd.comp hExternal)
  have hm : Measurable observe := measurable_pi_iff.mpr (fun t =>
    (measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun port =>
      measurable_left_state second ref hRef t d s v port)))).comp
        (NestedRoutingCoordinates.flatten Ω (Address d) d).symm.measurable)
  have hRight : trajectory first second external true = observe ∘
      NestedRoutingCoordinates.flatTransform (AdaptiveNetworkRouting.offset first second external) d := by
    funext pair t
    change trajectory first second external true pair t =
      state second second ref false t d ((NestedRoutingCoordinates.flatten Ω (Address d) d).symm
        (NestedRoutingCoordinates.flatTransform (AdaptiveNetworkRouting.offset first second external) d pair))
    unfold NestedRoutingCoordinates.flatTransform
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
    rw [state_transform first second external, history_trajectory]
  have hOrdinary : observe = trajectory second second ref false := by
    funext pair t
    exact history_trajectory second second ref false pair t
  rw [hRight, ← Measure.map_map hm (FlatNetworkRouting.routing_preserving μ p first second external hExternal).measurable,
    (FlatNetworkRouting.routing_preserving μ p first second external hExternal).map_eq, hOrdinary]
end ButterflyQueues.AdaptiveQueueStateLaw
