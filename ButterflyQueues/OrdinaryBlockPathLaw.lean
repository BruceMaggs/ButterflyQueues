module
public import ButterflyQueues.RealFifoBlockTransport
public import ButterflyQueues.LCFSBoundaryStateLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.OrdinaryBlockPathLaw
open Butterfly ButterflyDecomposition TailCoupling
variable {d s k : ℕ}

theorem routing_preserving (h : s + k ≤ d) (fixed : Component d s k) (p : unitInterval) :
    MeasurePreserving (RealFifoBlockTransport.routing h fixed)
      (RatedButterfly.routingLaw d p) (RatedButterfly.routingLaw k p) := by
  have hStage : MeasurePreserving
      (fun marks : Fin d → Marks d => fun j : Fin k => marks (stage h j))
      (RatedButterfly.routingLaw d p)
      (Measure.infinitePi (fun _ : Fin k => QueueInput.routingInputLaw (Address d) p)) := by
    refine ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply (stage h j)), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Fin d => QueueInput.routingInputLaw (Address d) p) (f := stage h) (stage_injective h)
  have hRow := ButterflyComponentLaws.source_law h fixed (QueueInput.inputLaw (bernoulliMeasure true false p))
  have hAddress : MeasurePreserving
      (fun rows : Fin k → Marks d => fun j => ButterflyComponentLaws.restrictSources fixed (rows j))
      (Measure.infinitePi (fun _ : Fin k => QueueInput.routingInputLaw (Address d) p))
      (RatedButterfly.routingLaw k p) := by
    refine ⟨measurable_pi_iff.mpr (fun j => hRow.measurable.comp (measurable_pi_apply j)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hRow.measurable)]
    simp only [QueueInput.routingInputLaw]
    simp_rw [hRow.map_eq]
    rfl
  exact hAddress.comp hStage

def restrict (h : s + k ≤ d) (fixed : Component d s k)
    (pair : Inputs d × (Fin d → Marks d)) : Inputs k × (Fin k → Marks k) :=
  (RealFifoBlockTransport.external fixed pair.1, RealFifoBlockTransport.routing h fixed pair.2)

theorem restrict_preserving (h : s + k ≤ d) (fixed : Component d s k)
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (p : unitInterval) :
    MeasurePreserving (restrict h fixed)
      ((Measure.infinitePi (fun _ : Address d => ν)).prod (RatedButterfly.routingLaw d p))
      ((Measure.infinitePi (fun _ : Address k => ν)).prod (RatedButterfly.routingLaw k p)) :=
  (ButterflyComponentLaws.source_law h fixed ν).prod (routing_preserving h fixed p)

def projection (h : s + k ≤ d) (fixed : Component d s k)
    (path : ℝ → Fin d → Address d → Bool → ENNReal) : ℝ → Fin k → Address k → Bool → ENNReal :=
  fun t j v port => path t (stage h j) (assemble fixed v) port

def cube (h : s + k ≤ d) (fixed : Component d s k)
    (state : Fin d → Address d → Bool → ENNReal) : Fin k → Address k → Bool → ENNReal :=
  fun j v port => state (stage h j) (assemble fixed v) port

theorem measurable_cube (h : s + k ≤ d) (fixed : Component d s k) : Measurable (cube h fixed) :=
  measurable_pi_iff.mpr (fun j => measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr
    (fun port => (measurable_pi_apply port).comp ((measurable_pi_apply (assemble fixed v)).comp
      (measurable_pi_apply (stage h j))))))

theorem measurable_projection (h : s + k ≤ d) (fixed : Component d s k) :
    Measurable (projection h fixed) :=
  measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun j => measurable_pi_iff.mpr (fun v =>
    measurable_pi_iff.mpr (fun port => (measurable_pi_apply port).comp
      ((measurable_pi_apply (assemble fixed v)).comp ((measurable_pi_apply (stage h j)).comp
        (measurable_pi_apply t)))))))

/-- The actual FIFO prefix path restricted to an initial block is
exactly the smaller ordinary FIFO path with the restricted sources/marks. -/
theorem path_eq (h : 0 + k ≤ d) (fixed : Component d 0 k) (pair : Inputs d × (Fin d → Marks d)) :
    projection h fixed (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) pair) =
      LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) (restrict h fixed pair) := by
  funext t j v port
  change queueWorkload
    (FifoLayerAccounting.routed
      (FifoPrefixAccounting.arrivals pair.1 pair.2 (0 + j.val) (by omega))
        (pair.2 (stage h j)) (assemble fixed v) port) 0 t =
    queueWorkload
      (FifoLayerAccounting.routed
        (FifoPrefixAccounting.arrivals (RealFifoBlockTransport.external fixed pair.1)
          (RealFifoBlockTransport.routing h fixed pair.2) j.val j.isLt.le)
          (RealFifoBlockTransport.routing h fixed pair.2 j) v port) 0 t
  unfold FifoLayerAccounting.routed NatRoutingPoints.select
  rw [RealFifoBlockTransport.global_arrivals_transport h fixed pair.2 pair.1 j.val j.isLt.le v]
  rfl

/-- Complete path-law restriction, including the independent original
sources and every local routing choice of the smaller butterfly. -/
theorem path_law (h : 0 + k ≤ d) (fixed : Component d 0 k)
    (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (p : unitInterval) :
    ((Measure.infinitePi (fun _ : Address d => ν)).prod (RatedButterfly.routingLaw d p)).map
      (projection h fixed ∘ LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)) =
    ((Measure.infinitePi (fun _ : Address k => ν)).prod (RatedButterfly.routingLaw k p)).map
      (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)) := by
  have hEq : projection h fixed ∘ LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) =
      LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) ∘ restrict h fixed := by
    funext pair
    exact path_eq h fixed pair
  rw [hEq, ← Measure.map_map (LCFSBoundaryStateLaw.measurable_ordinary _)
    (restrict_preserving h fixed ν p).measurable, (restrict_preserving h fixed ν p).map_eq]
end ButterflyQueues.OrdinaryBlockPathLaw
