module
public import ButterflyQueues.LCFSSourceRootSampling
public import Mathlib.MeasureTheory.Constructions.Pi

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
noncomputable section

namespace ButterflyQueues.IIDArrayPair
variable {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

def zip (pair : (ι → A) × (ι → B)) (i : ι) : A × B := (pair.1 i, pair.2 i)

theorem measurable_zip : Measurable (zip (ι := ι) (A := A) (B := B)) :=
  measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

theorem finite_zip_preserving (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Finset ι) :
    MeasurePreserving (fun pair : (ι → A) × (ι → B) => fun i : s => (pair.1 i, pair.2 i))
      ((Measure.infinitePi (fun _ : ι => μ)).prod (Measure.infinitePi (fun _ : ι => ν)))
      (Measure.pi (fun _ : s => μ.prod ν)) := by
  have hA : MeasurePreserving s.restrict (Measure.infinitePi (fun _ : ι => μ))
      (Measure.pi (fun _ : s => μ)) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val), Measure.infinitePi_map_restrict _⟩
  have hB : MeasurePreserving s.restrict (Measure.infinitePi (fun _ : ι => ν))
      (Measure.pi (fun _ : s => ν)) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val), Measure.infinitePi_map_restrict _⟩
  exact (MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow A B s)
    (measurePreserving_arrowProdEquivProdArrow A B s (fun _ => μ) (fun _ => ν))).comp (hA.prod hB)

/-- Independently sampled iid arrays can be zipped coordinatewise into
one iid array with product mark law. -/
theorem zip_preserving (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (zip (ι := ι))
      ((Measure.infinitePi (fun _ : ι => μ)).prod (Measure.infinitePi (fun _ : ι => ν)))
      (Measure.infinitePi (fun _ : ι => μ.prod ν)) := by
  classical
  refine ⟨measurable_zip, Measure.eq_infinitePi _ (fun s t ht => ?_)⟩
  have hBox : MeasurableSet (Set.univ.pi (fun i : s => t i)) :=
    MeasurableSet.univ_pi (fun i => ht i)
  have hSet : (s : Set ι).pi t = s.restrict ⁻¹' (Set.univ.pi (fun i : s => t i)) := by
    ext array
    simp only [Set.mem_pi, Set.mem_preimage, Set.mem_univ, forall_const, Finset.restrict]
    simp
  have hRestrict : Measurable (s.restrict : (ι → A × B) → s → A × B) :=
    measurable_pi_iff.mpr (fun i : s => measurable_pi_apply i.val)
  rw [hSet, ← Measure.map_apply hRestrict hBox, Measure.map_map hRestrict measurable_zip]
  change (Measure.map (fun pair : (ι → A) × (ι → B) => fun i : s => (pair.1 i, pair.2 i)) _)
    (Set.univ.pi (fun i : s => t i)) = _
  rw [(finite_zip_preserving μ ν s).map_eq, Measure.pi_pi]
  exact s.prod_coe_sort (fun i => (μ.prod ν) (t i))

/-- Pull independence back along a map preserving the entire joint law. -/
theorem pullback_indep {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Ω'}
    {h : Ω → Ω'} (hp : MeasurePreserving h μ ν) {f : Ω' → X} {g : Ω' → Y}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g ν) :
    IndepFun (f ∘ h) (g ∘ h) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hEq (u : Set Ω') (hu : MeasurableSet u) : μ (h ⁻¹' u) = ν u := by
    rw [← hp.map_eq, Measure.map_apply hp.measurable hu]
  change μ (h ⁻¹' (f ⁻¹' s) ∩ h ⁻¹' (g ⁻¹' t)) =
    μ (h ⁻¹' (f ⁻¹' s)) * μ (h ⁻¹' (g ⁻¹' t))
  rw [← Set.preimage_inter, hEq _ ((hs.preimage hf).inter (ht.preimage hg)),
    hEq _ (hs.preimage hf), hEq _ (ht.preimage hg)]
  exact hi.measure_inter_preimage_eq_mul s t hs ht
end ButterflyQueues.IIDArrayPair
