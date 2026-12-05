module
public import ButterflyQueues.SourceIntensity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.PoissonFiniteSums

theorem poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  apply Measure.ext_of_singleton
  intro n
  cases n <;> simp [poissonMeasure_singleton]

/-- Finite sums of mutually independent Poisson counts, allowing zero rates. -/
theorem sum_law {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ≥0∞} {r : ι → ℝ≥0}
    (hInd : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hLaw : ∀ i, HasLaw (X i) ((poissonMeasure (r i)).map (fun n : ℕ => (n : ℝ≥0∞))) μ)
    (S : Finset ι) :
    HasLaw (fun ω => ∑ i ∈ S, X i ω)
      ((poissonMeasure (∑ i ∈ S, r i)).map (fun n : ℕ => (n : ℝ≥0∞))) μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, poisson_zero, Measure.map_dirac, Nat.cast_zero]
    exact ⟨measurable_const.aemeasurable, by simp⟩
  | @insert i S hi ih =>
    have ih' : HasLaw (∑ j ∈ S, X j) ((poissonMeasure (∑ j ∈ S, r j)).map (fun n : ℕ => (n : ℝ≥0∞))) μ := by
      simpa only [Finset.sum_fn] using ih
    have h := (hInd.indepFun_finsetSum_of_notMem hMeas hi).symm.hasLaw_add_map_cast_poissonMeasure
      (hLaw i) ih'
    simpa only [Finset.sum_insert hi, Finset.sum_fn, Pi.add_def] using h

/-- Additivity of the counting measure transfers the finite-sum law to
any disjoint finite collection of measurable arrival regions. -/
theorem union_law {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {events : Ω → Measure E}
    {sets : ι → Set E} {r : ι → ℝ≥0}
    (hInd : iIndepFun (fun i ω => events ω (sets i)) μ)
    (hMeas : ∀ i, Measurable (fun ω => events ω (sets i)))
    (hLaw : ∀ i, HasLaw (fun ω => events ω (sets i))
      ((poissonMeasure (r i)).map (fun n : ℕ => (n : ℝ≥0∞))) μ)
    (S : Finset ι) (hDisj : (↑S : Set ι).PairwiseDisjoint sets)
    (hSets : ∀ i ∈ S, MeasurableSet (sets i)) :
    HasLaw (fun ω => events ω (⋃ i ∈ S, sets i))
      ((poissonMeasure (∑ i ∈ S, r i)).map (fun n : ℕ => (n : ℝ≥0∞))) μ := by
  apply (sum_law hInd hMeas hLaw S).congr
  exact Filter.Eventually.of_forall (fun ω => measure_biUnion_finset hDisj hSets)

end ButterflyQueues.PoissonFiniteSums
