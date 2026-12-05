module
public import ButterflyQueues.OrdinaryBlockPathLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.ButterflyAddressTranslation
open Butterfly TailCoupling
variable {d : ℕ}

def translate (c v : Address d) : Address d := fun i => Bool.xor (v i) (c i)

theorem involutive (c : Address d) : Function.Involutive (translate c) := by
  intro v
  funext i
  change Bool.xor (Bool.xor (v i) (c i)) (c i) = v i
  cases v i <;> cases c i <;> rfl

theorem transitive (v w : Address d) : translate (fun i => Bool.xor (v i) (w i)) v = w := by
  funext i
  change Bool.xor (v i) (Bool.xor (v i) (w i)) = w i
  cases v i <;> cases w i <;> rfl

theorem flip_commute (c v : Address d) (s : Fin d) : translate c (flipBit s v) = flipBit s (translate c v) := by
  funext i
  by_cases hi : i = s
  · subst i
    change Bool.xor (flipBit s v s) (c s) = flipBit s (translate c v) s
    rw [flipBit_apply_self, flipBit_apply_self]
    change Bool.xor (!(v s)) (c s) = !(Bool.xor (v s) (c s))
    cases v s <;> cases c s <;> rfl
  · change Bool.xor (flipBit s v i) (c i) = flipBit s (translate c v) i
    rw [flipBit_apply_of_ne _ _ _ hi, flipBit_apply_of_ne _ _ _ hi]
    rfl

def sources (c : Address d) {E : Type*} (array : Address d → E) : Address d → E := fun v => array (translate c v)

theorem sources_preserving (c : Address d) {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (sources c) (Measure.infinitePi (fun _ : Address d => ν))
      (Measure.infinitePi (fun _ : Address d => ν)) := by
  refine ⟨measurable_pi_iff.mpr (fun v => measurable_pi_apply (translate c v)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Address d => ν)
    (f := translate c) (involutive c).injective

def routing (c : Address d) (marks : Fin d → Marks d) : Fin d → Marks d := fun s => sources c (marks s)

theorem routing_preserving (c : Address d) (p : unitInterval) :
    MeasurePreserving (routing c) (RatedButterfly.routingLaw d p) (RatedButterfly.routingLaw d p) := by
  have hRow := sources_preserving c (QueueInput.inputLaw (bernoulliMeasure true false p))
  refine ⟨measurable_pi_iff.mpr (fun s => hRow.measurable.comp (measurable_pi_apply s)), ?_⟩
  change (Measure.infinitePi (fun _ : Fin d => QueueInput.routingInputLaw (Address d) p)).map
    (fun marks s => sources c (marks s)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => hRow.measurable)]
  simp only [QueueInput.routingInputLaw]
  simp_rw [hRow.map_eq]
  rfl

def reroute (c : Address d) (pair : Inputs d × (Fin d → Marks d)) := (sources c pair.1, routing c pair.2)

theorem reroute_preserving (c : Address d) (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (p : unitInterval) :
    MeasurePreserving (reroute c)
      ((Measure.infinitePi (fun _ : Address d => ν)).prod (RatedButterfly.routingLaw d p))
      ((Measure.infinitePi (fun _ : Address d => ν)).prod (RatedButterfly.routingLaw d p)) :=
  (sources_preserving c ν).prod (routing_preserving c p)

theorem arrivals_eq (c : Address d) (pair : Inputs d × (Fin d → Marks d))
    (n : ℕ) (hn : n ≤ d) (v : Address d) :
    FifoPrefixAccounting.arrivals (reroute c pair).1 (reroute c pair).2 n hn v =
      FifoPrefixAccounting.arrivals pair.1 pair.2 n hn (translate c v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [FifoPrefixAccounting.arrivals_succ, FifoPrefixAccounting.arrivals_succ]
    unfold FifoLayerAccounting.incoming FifoLayerAccounting.departures FifoLayerAccounting.routed NatRoutingPoints.select
    rw [ih (by omega) v, ih (by omega) (flipBit ⟨n, by omega⟩ v), flip_commute]
    simp only [reroute, routing, sources, flip_commute]

def cube (c : Address d) (state : Fin d → Address d → Bool → ENNReal) :=
  fun s v port => state s (translate c v) port

theorem measurable_cube (c : Address d) : Measurable (cube c) :=
  measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr
    (fun port => (measurable_pi_apply port).comp ((measurable_pi_apply (translate c v)).comp (measurable_pi_apply s)))))

def projection (c : Address d) (path : ℝ → Fin d → Address d → Bool → ENNReal) := fun t => cube c (path t)

theorem measurable_projection (c : Address d) : Measurable (projection c) :=
  measurable_pi_iff.mpr (fun t => (measurable_cube c).comp (measurable_pi_apply t))

theorem path_eq (c : Address d) (pair : Inputs d × (Fin d → Marks d)) :
    LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) (reroute c pair) =
      projection c (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) pair) := by
  funext t s v port
  change queueWorkload (FifoLayerAccounting.routed
    (FifoPrefixAccounting.arrivals (reroute c pair).1 (reroute c pair).2 s.val s.isLt.le)
      ((reroute c pair).2 s) v port) 0 t = _
  unfold FifoLayerAccounting.routed NatRoutingPoints.select
  rw [arrivals_eq]
  rfl

theorem path_law (c : Address d) (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure ν] (p : unitInterval) :
    ((Measure.infinitePi (fun _ : Address d => ν)).prod (RatedButterfly.routingLaw d p)).map
      (projection c ∘ LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)) =
    ((Measure.infinitePi (fun _ : Address d => ν)).prod (RatedButterfly.routingLaw d p)).map
      (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)) := by
  have hEq : projection c ∘ LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) =
      LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) ∘ reroute c := by
    funext pair
    exact (path_eq c pair).symm
  rw [hEq, ← Measure.map_map (LCFSBoundaryStateLaw.measurable_ordinary _)
    (reroute_preserving c ν p).measurable, (reroute_preserving c ν p).map_eq]
end ButterflyQueues.ButterflyAddressTranslation
