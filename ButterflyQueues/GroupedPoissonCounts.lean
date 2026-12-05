module
public import ButterflyQueues.IndependentGroups
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.GroupedPoissonCounts
variable {I J Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : I → Ω → ℝ≥0∞} {rates : I → ℝ≥0}

theorem independent (hInd : iIndepFun X P) (hMeas : ∀ i, Measurable (X i))
    (G : J → Finset I) (hG : Pairwise (fun j k => Disjoint (G j) (G k))) :
    iIndepFun (fun j ω => ∑ i ∈ G j, X i ω) P := by
  have h := IndependentGroups.grouped hInd hMeas G hG
    (fun j values => ∑ i : G j, values i)
    (fun j => Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hSum (j : J) (ω : Ω) : (∑ i : G j, X i ω) = ∑ i ∈ G j, X i ω :=
    (G j).sum_coe_sort (fun i => X i ω)
  simpa only [hSum] using h

/-- Sums over disjoint finite groups of an independent Poisson family
have the exact joint independent Poisson law, including empty groups. -/
theorem joint_law [Fintype J] (hInd : iIndepFun X P) (hMeas : ∀ i, Measurable (X i))
    (hLaw : ∀ i, HasLaw (X i) ((poissonMeasure (rates i)).map (fun n : ℕ => (n : ℝ≥0∞))) P)
    (G : J → Finset I) (hG : Pairwise (fun j k => Disjoint (G j) (G k))) :
    P.map (fun ω j => ∑ i ∈ G j, X i ω) =
      Measure.pi (fun j => (poissonMeasure (∑ i ∈ G j, rates i)).map (fun n : ℕ => (n : ℝ≥0∞))) :=
  ((independent hInd hMeas G hG).hasLaw_pi (fun j => PoissonFiniteSums.sum_law hInd hMeas hLaw (G j))).map_eq
end ButterflyQueues.GroupedPoissonCounts
