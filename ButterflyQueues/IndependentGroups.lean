module
public import ButterflyQueues.PoissonFiniteSums

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

namespace ButterflyQueues.IndependentGroups

/-- Measurable functions of disjoint finite groups of an independent
family are mutually independent, including empty groups. -/
theorem grouped {Ω I J B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    {X : ∀ i, Ω → A i} (hInd : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (G : J → Finset I) (hG : Pairwise (fun j k => Disjoint (G j) (G k)))
    (g : ∀ j, ((i : G j) → A i) → B) (hg : ∀ j, Measurable (g j)) :
    iIndepFun (fun j ω => g j (fun i => X i ω)) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on with
  | empty => intro sets hSets; simp
  | @insert j S hj ih =>
    intro sets hSets
    let U := S.biUnion G
    have hMem (k : J) (hk : k ∈ S) (i : G k) : (i : I) ∈ U :=
      Finset.mem_biUnion.mpr ⟨k, hk, i.property⟩
    let embed (k : J) (hk : k ∈ S) (u : (i : U) → A i) : (i : G k) → A i :=
      fun i => u ⟨i, hMem k hk i⟩
    have hEmbed (k : J) (hk : k ∈ S) : Measurable (embed k hk) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    let E : Set ((i : U) → A i) := ⋂ k : S, (g k ∘ embed k k.property) ⁻¹' sets k
    have hE : MeasurableSet E := by
      apply MeasurableSet.iInter
      intro k
      exact (hSets k (Finset.mem_insert_of_mem k.property)).preimage ((hg k).comp (hEmbed k k.property))
    have hGU : Disjoint (G j) U := by
      apply Finset.disjoint_left.mpr
      intro i hi hiU
      obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hiU
      exact Finset.disjoint_left.mp (hG (show j ≠ k from fun hjk => hj (hjk.symm ▸ hk))) hi hik
    have hFactor := (hInd.indepFun_finset (G j) U hGU hX).measure_inter_preimage_eq_mul
      ((g j) ⁻¹' sets j) E ((hSets j (Finset.mem_insert_self j S)).preimage (hg j)) hE
    have hEP : (fun ω (i : U) => X i ω) ⁻¹' E =
        ⋂ k ∈ S, (fun ω => g k (fun i => X i ω)) ⁻¹' sets k := by
      ext ω
      simp only [E, Set.mem_preimage, Set.mem_iInter, Function.comp_apply, embed]
      constructor
      · intro h k hk; exact h ⟨k, hk⟩
      · intro h k; exact h k k.property
    rw [hEP] at hFactor
    have hJoint : (⋂ k ∈ (insert j S : Finset J), (fun ω => g k (fun i => X i ω)) ⁻¹' sets k) =
        ((fun ω (i : G j) => X i ω) ⁻¹' ((g j) ⁻¹' sets j)) ∩
          (⋂ k ∈ S, (fun ω => g k (fun i => X i ω)) ⁻¹' sets k) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_insert, forall_eq_or_imp, Set.mem_inter_iff, Set.mem_preimage]
    rw [hJoint, hFactor, Finset.prod_insert hj, ih (fun k hk => hSets k (Finset.mem_insert_of_mem hk))]
    rfl

end ButterflyQueues.IndependentGroups
