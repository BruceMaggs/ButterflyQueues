module
public import ButterflyQueues.IIDInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory

namespace ButterflyQueues.IIDSplit

abbrev NonzeroIndex := {i : ℤ // i ≠ 0}

variable {E : Type*} [MeasurableSpace E]

def rest (sample : ℤ → E) : NonzeroIndex → E := fun i => sample i

noncomputable def restLaw (ν : Measure E) : Measure (NonzeroIndex → E) :=
  Measure.infinitePi (fun _ : NonzeroIndex => ν)

theorem measurable_rest : Measurable (rest (E := E)) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i : ℤ))

theorem split_preserving (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun sample : ℤ → E => (sample 0, rest sample))
      (QueueInput.inputLaw ν) (ν.prod (restLaw ν)) := by
  have hIndependent : iIndepFun (fun i : ℤ => fun sample : ℤ → E => sample i)
      (QueueInput.inputLaw ν) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hDisjoint : Disjoint {i : ℤ | i = 0} {i : ℤ | i ≠ 0} := by
    apply Set.disjoint_left.mpr
    intro i hZero hNonzero
    exact hNonzero hZero
  have hGroups := iIndepFun.indepFun_set {i : ℤ | i = 0} {i : ℤ | i ≠ 0}
    hDisjoint hIndependent (fun i => measurable_pi_apply i)
  have hScalar : (fun sample : ℤ → E => sample 0) ⟂ᵢ[QueueInput.inputLaw ν] rest := by
    exact hGroups.comp
      (φ := fun values : {i : ℤ // i = 0} → E => values ⟨0, rfl⟩) (ψ := id)
      (measurable_pi_apply (⟨0, rfl⟩ : {i : ℤ // i = 0})) measurable_id
  have hRest : (QueueInput.inputLaw ν).map (rest (E := E)) = restLaw ν :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν)
      (f := fun i : NonzeroIndex => (i : ℤ)) Subtype.val_injective
  refine ⟨(measurable_pi_apply 0).prodMk measurable_rest, ?_⟩
  have hMap := hScalar.map_prod_eq_prod_map_map (measurable_pi_apply (0 : ℤ)).aemeasurable
    measurable_rest.aemeasurable
  rw [(QueueInput.coordinate_preserving ν 0).map_eq, hRest] at hMap
  exact hMap

end ButterflyQueues.IIDSplit
