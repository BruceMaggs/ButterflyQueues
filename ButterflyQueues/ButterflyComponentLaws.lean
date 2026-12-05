module
public import ButterflyQueues.ButterflyBlockTransport
public import Mathlib.Probability.Independence.InfinitePi
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ButterflyQueues.ButterflyComponentLaws
open ButterflyQueues.Butterfly ButterflyQueues.ButterflyDecomposition

variable {d s k : ℕ}

theorem assemble_injective (h : s + k ≤ d) (fixed : Component d s k) :
    Function.Injective (assemble fixed : Address k → Address d) := by
  intro a b hab
  funext j
  have hj := congrFun hab (stage h j)
  simpa only [assemble_stage] using hj

def restrictSources {E : Type*} (fixed : Component d s k) (sources : Address d → E) : Address k → E :=
  fun address => sources (assemble fixed address)

theorem source_law (h : s + k ≤ d) (fixed : Component d s k)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (restrictSources fixed)
      (Measure.infinitePi (fun _ : Address d => ν)) (Measure.infinitePi (fun _ : Address k => ν)) := by
  refine ⟨measurable_pi_iff.mpr (fun a => measurable_pi_apply (assemble fixed a)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Address d => ν) (f := assemble fixed) (assemble_injective h fixed)

def nodeEmbed (h : s + k ≤ d) (fixed : Component d s k) (node : Fin k × Address k) : Fin d × Address d :=
  (stage h node.1, assemble fixed node.2)

theorem nodeEmbed_injective (h : s + k ≤ d) (fixed : Component d s k) : Function.Injective (nodeEmbed h fixed) := by
  intro a b hab
  apply Prod.ext
  · exact stage_injective h (congrArg Prod.fst hab)
  · exact assemble_injective h fixed (congrArg Prod.snd hab)

def restrictRouting {E : Type*} (h : s + k ≤ d) (fixed : Component d s k)
    (marks : (Fin d × Address d) → E) : (Fin k × Address k) → E := fun node => marks (nodeEmbed h fixed node)

/-- Spatial and stage relabeling leaves the complete iid routing law
unchanged, including all local arrival-indexed routing decisions. -/
theorem routing_law (h : s + k ≤ d) (fixed : Component d s k)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (restrictRouting h fixed)
      (Measure.infinitePi (fun _ : Fin d × Address d => ν))
      (Measure.infinitePi (fun _ : Fin k × Address k => ν)) := by
  refine ⟨measurable_pi_iff.mpr (fun node => measurable_pi_apply (nodeEmbed h fixed node)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin d × Address d => ν) (f := nodeEmbed h fixed) (nodeEmbed_injective h fixed)

/-- Restriction to a component preserves both external-source and routing
laws jointly, so their independence is preserved too. -/
theorem input_routing_law (h : s + k ≤ d) (fixed : Component d s k)
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (ν : Measure E) (η : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    MeasurePreserving (fun pair : (Address d → E) × ((Fin d × Address d) → F) =>
      (restrictSources fixed pair.1, restrictRouting h fixed pair.2))
      ((Measure.infinitePi (fun _ : Address d => ν)).prod (Measure.infinitePi (fun _ : Fin d × Address d => η)))
      ((Measure.infinitePi (fun _ : Address k => ν)).prod (Measure.infinitePi (fun _ : Fin k × Address k => η))) :=
  (source_law h fixed ν).prod (routing_law h fixed η)

/-- Disjoint components receive independent source tuples under the
original iid source law; this is not an assumed stream independence. -/
theorem sources_independent (h : s + k ≤ d) (left right : Component d s k) (hne : left ≠ right)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    IndepFun (restrictSources left : (Address d → E) → Address k → E) (restrictSources right)
      (Measure.infinitePi (fun _ : Address d => ν)) := by
  classical
  have hOutside (fixed : Component d s k) (a : Address k) : outside (assemble fixed a) = fixed :=
    congrArg (fun p : Component d s k × Address k => p.1) ((addressEquiv h).right_inv (fixed, a))
  have hDisjoint : Disjoint (Set.range (assemble left : Address k → Address d)) (Set.range (assemble right : Address k → Address d)) := by
    apply Set.disjoint_left.mpr
    rintro address ⟨a, rfl⟩ ⟨b, hb⟩
    apply hne
    have he := congrArg (outside : Address d → Component d s k) hb
    rw [hOutside, hOutside] at he
    exact he.symm
  have hIid : iIndepFun (fun address : Address d => fun sources : Address d → E => sources address)
      (Measure.infinitePi (fun _ : Address d => ν)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hInd := hIid.indepFun_set _ _ hDisjoint (fun address => measurable_pi_apply address)
  exact hInd.comp
    (measurable_pi_iff.mpr (fun a => measurable_pi_apply ⟨assemble left a, ⟨a, rfl⟩⟩))
    (measurable_pi_iff.mpr (fun a => measurable_pi_apply ⟨assemble right a, ⟨a, rfl⟩⟩))
end ButterflyQueues.ButterflyComponentLaws
