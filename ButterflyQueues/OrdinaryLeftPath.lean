module
public import ButterflyQueues.LCFSBoundaryStateLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.OrdinaryLeftPath
open Butterfly TailCoupling
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

theorem state_eq (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (t : ℝ) (n : ℕ) (history : NestedRoutingLaw.History Ω (Address d) n) :
    AdaptiveQueueStateLaw.state first second external false t n history =
      AdaptiveQueueStateLaw.state first first (fun source => ((external source).1, (external source).1))
        false t n history := by
  induction n with
  | zero => funext s; exact Fin.elim0 s
  | succ n ih =>
    funext s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · simp only [AdaptiveQueueStateLaw.state, Fin.lastCases_last, Bool.false_eq_true, ite_false]
      by_cases hn : n < d
      · simp only [dite_eq_left hn]
        rw [← FlatNetworkRouting.left_inputs_eq first second external n,
          ← FlatNetworkRouting.left_inputs_eq first first (fun source => ((external source).1, (external source).1)) n]
      · simp only [dite_eq_right hn]
    · simpa only [AdaptiveQueueStateLaw.state, Fin.lastCases_castSucc] using congrFun (ih history.1) j

/-- The left side uses precisely its original arrivals and routing;
the alignment of the comparison side does not alter its physical path. -/
theorem trajectory_eq (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (pair : Ω × (Fin d → Marks d)) :
    AdaptiveQueueStateLaw.trajectory first second external false pair =
      LCFSBoundaryStateLaw.ordinary first ((external pair.1).1, pair.2) := by
  funext t
  rw [← AdaptiveQueueStateLaw.history_trajectory, state_eq,
    AdaptiveQueueStateLaw.history_trajectory]
  rfl
end ButterflyQueues.OrdinaryLeftPath
