module
public import ButterflyQueues.AdaptiveNetworkRouting
public import ButterflyQueues.NestedRoutingCoordinates
public import ButterflyQueues.RatedButterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ButterflyQueues.FlatNetworkRouting
open Butterfly TailCoupling NestedRoutingLaw NestedRoutingCoordinates
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

theorem source_flatten (ι : Type) (n : ℕ) (history : History Ω ι n) :
    (flatten Ω ι n history).1 = NestedRoutingLaw.source n history := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih history.1

theorem flatTransform_source {ι : Type} (offset : (n : ℕ) → History Ω ι n → ι → ℤ)
    (n : ℕ) (pair : Ω × (Fin n → NestedRoutingLaw.Marks ι)) :
    (flatTransform offset n pair).1 = pair.1 := by
  unfold flatTransform
  dsimp only [Function.comp_apply]
  rw [source_flatten, NestedRoutingLaw.source_transform, ← source_flatten,
    MeasurableEquiv.apply_symm_apply]

def fromArray (source : Ω) (marks : Fin d → TailCoupling.Marks d) :
    (n : ℕ) → n ≤ d → History Ω (Address d) n
  | 0, _ => source
  | n + 1, hn => (fromArray source marks n (by omega), marks ⟨n, by omega⟩)

theorem flatten_succ_split (n : ℕ) (history : History Ω (Address d) n) (marks : TailCoupling.Marks d) :
    splitLast (Address d) n ((flatten Ω (Address d) (n + 1) (history, marks)).2) =
      ((flatten Ω (Address d) n history).2, marks) := by
  change splitLast (Address d) n ((splitLast (Address d) n).symm _) = _
  exact (splitLast (Address d) n).apply_symm_apply _

theorem flatten_fromArray (source : Ω) (marks : Fin d → TailCoupling.Marks d)
    (n : ℕ) (hn : n ≤ d) :
    flatten Ω (Address d) n (fromArray source marks n hn) =
      (source, fun i : Fin n => marks ⟨i.val, by omega⟩) := by
  induction n with
  | zero =>
    apply Prod.ext
    · rfl
    · funext i; exact Fin.elim0 i
  | succ n ih =>
    have hOld := ih (show n ≤ d by omega)
    apply Prod.ext
    · change (flatten Ω (Address d) n (fromArray source marks n _)).1 = source
      exact congrArg Prod.fst hOld
    · have hs := flatten_succ_split n (fromArray source marks n (by omega)) (marks ⟨n, by omega⟩)
      rw [splitLast_apply] at hs
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact congrArg Prod.snd hs
      · have h := congrFun (congrArg Prod.fst hs) j
        rw [hOld] at h
        exact h

theorem fromArray_full (source : Ω) (marks : Fin d → TailCoupling.Marks d) :
    fromArray source marks d le_rfl = (flatten Ω (Address d) d).symm (source, marks) := by
  apply (flatten Ω (Address d) d).injective
  rw [(flatten Ω (Address d) d).apply_symm_apply, flatten_fromArray]

theorem inputs_fromArray (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (source : Ω) (marks : Fin d → TailCoupling.Marks d) (n : ℕ) (hn : n ≤ d) :
    AdaptiveNetworkRouting.inputs first second external n (fromArray source marks n hn) =
      TailCoupling.network d first second marks (external source) n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if h : n < d then
      step ⟨n, h⟩ (first ⟨n, h⟩) (second ⟨n, h⟩) (marks ⟨n, by omega⟩)
        (AdaptiveNetworkRouting.inputs first second external n (fromArray source marks n _))
      else AdaptiveNetworkRouting.inputs first second external n (fromArray source marks n _)) = _
    rw [dite_eq_left (show n < d by omega), ih]
    rfl

theorem singleStep_left (stage : Fin d) (first second : InitialLayer d)
    (marks : TailCoupling.Marks d) (x : Inputs d × Inputs d) :
    AdaptiveNetworkRouting.singleStep stage first marks x.1 = (step stage first second marks x).1 := rfl

theorem left_inputs_eq (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (n : ℕ) (history : History Ω (Address d) n) :
    AdaptiveNetworkRouting.singleInputs first (fun source => (external source).1) n history =
      (AdaptiveNetworkRouting.inputs first second external n history).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < d
    · simp only [AdaptiveNetworkRouting.singleInputs, AdaptiveNetworkRouting.inputs, dite_eq_left hn]
      rw [ih history.1]
      exact singleStep_left ⟨n, hn⟩ (first ⟨n, hn⟩) (second ⟨n, hn⟩) history.2 _
    · simp only [AdaptiveNetworkRouting.singleInputs, AdaptiveNetworkRouting.inputs, dite_eq_right hn]
      exact ih history.1

/-- The original full finite routing array is transformed without
changing its joint law with the original upstream source. -/
theorem routing_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) :
    MeasurePreserving
      (flatTransform (AdaptiveNetworkRouting.offset first second external) d)
      (μ.prod (RatedButterfly.routingLaw d p)) (μ.prod (RatedButterfly.routingLaw d p)) :=
  flatTransform_preserving μ p (AdaptiveNetworkRouting.offset first second external)
    (fun n v => AdaptiveNetworkRouting.measurable_offset first second external hExternal n v) d

theorem right_full_inputs_eq (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (source : Ω) (marks : Fin d → TailCoupling.Marks d) :
    (TailCoupling.network d first second marks (external source) d le_rfl).2 =
      AdaptiveNetworkRouting.singleInputs second (fun source => (external source).2) d
        ((flatten Ω (Address d) d).symm
          (flatTransform (AdaptiveNetworkRouting.offset first second external) d (source, marks))) := by
  rw [← inputs_fromArray, fromArray_full]
  rw [← AdaptiveNetworkRouting.right_inputs_eq]
  unfold flatTransform
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

/-- The right-hand terminal input vector of the actual coupled FIFO
network has exactly the ordinary FIFO law on its reference inputs. -/
theorem right_full_inputs_law (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (first second : Fin d → InitialLayer d) (external : Ω → Inputs d × Inputs d)
    (hExternal : Measurable external) :
    (μ.prod (RatedButterfly.routingLaw d p)).map
        (fun pair => (TailCoupling.network d first second pair.2 (external pair.1) d le_rfl).2) =
      (μ.prod (RatedButterfly.routingLaw d p)).map
        (fun pair => (TailCoupling.network d second second pair.2
          ((external pair.1).2, (external pair.1).2) d le_rfl).1) := by
  let observe (pair : Ω × (Fin d → TailCoupling.Marks d)) :=
    AdaptiveNetworkRouting.singleInputs second (fun source => (external source).2) d
      ((flatten Ω (Address d) d).symm pair)
  have hRight : Measurable (fun source => (external source).2) := measurable_snd.comp hExternal
  have hObserve : Measurable observe :=
    (AdaptiveNetworkRouting.measurable_singleInputs second _ hRight d).comp
      (flatten Ω (Address d) d).symm.measurable
  have hLeftMap : (fun pair : Ω × (Fin d → TailCoupling.Marks d) =>
      (TailCoupling.network d first second pair.2 (external pair.1) d le_rfl).2) =
        observe ∘ flatTransform (AdaptiveNetworkRouting.offset first second external) d := by
    funext pair
    exact right_full_inputs_eq first second external pair.1 pair.2
  have hOrdinary (pair : Ω × (Fin d → TailCoupling.Marks d)) : observe pair =
      (TailCoupling.network d second second pair.2 ((external pair.1).2, (external pair.1).2) d le_rfl).1 := by
    rw [← inputs_fromArray second second (fun source => ((external source).2, (external source).2)), fromArray_full]
    exact left_inputs_eq second second (fun source => ((external source).2, (external source).2)) d _
  rw [hLeftMap, ← Measure.map_map hObserve (routing_preserving μ p first second external hExternal).measurable,
    (routing_preserving μ p first second external hExternal).map_eq]
  exact congrArg (fun f => (μ.prod (RatedButterfly.routingLaw d p)).map f) (funext hOrdinary)
end ButterflyQueues.FlatNetworkRouting
