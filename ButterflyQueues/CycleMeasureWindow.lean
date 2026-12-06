module
public import ButterflyQueues.PSCycleWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.CycleMeasureWindow

theorem restrict_finite (μ : ℤ → Measure ℝ) (J : Set ℝ) (hJ : MeasurableSet J)
    (indices : Finset ℤ) (hIn : ∀ i ∈ indices, (μ i).restrict J = μ i)
    (hOut : ∀ i ∉ indices, (μ i).restrict J = 0) :
    (Measure.sum μ).restrict J = ∑ i ∈ indices, μ i := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter hJ)]
  calc
    (∑' i, μ i (s ∩ J)) = ∑ i ∈ indices, μ i (s ∩ J) := by
      apply tsum_eq_sum
      intro i hi
      have h := congrArg (fun ν : Measure ℝ => ν s) (hOut i hi)
      simpa [Measure.restrict_apply hs] using h
    _ = ∑ i ∈ indices, μ i s := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (Measure.restrict_apply hs).symm.trans (congrArg (fun ν : Measure ℝ => ν s) (hIn i hi))
    _ = (∑ i ∈ indices, μ i) s := by simp

theorem restrict_cycles (μ : ℤ → Measure ℝ) (cut : ℤ → ℝ) (hCut : Monotone cut)
    (hSupport : ∀ i, ∀ᵐ t ∂μ i, t ∈ Ioc (cut i) (cut (i + 1))) (a b : ℤ) :
    (Measure.sum μ).restrict (Ioc (cut a) (cut b)) = ∑ i ∈ Finset.Ico a b, μ i := by
  apply restrict_finite μ _ measurableSet_Ioc
  · intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hSupport i] with t ht
    exact ⟨lt_of_le_of_lt (hCut hai) ht.1, ht.2.trans (hCut (by omega))⟩
  · intro i hi
    apply Measure.restrict_eq_zero.mpr
    have hAvoid : ∀ᵐ t ∂μ i, t ∉ Ioc (cut a) (cut b) := by
      filter_upwards [hSupport i] with t ht
      intro hMem
      have hCases : i < a ∨ b ≤ i := by simpa only [Finset.mem_Ico, not_and_or, not_le, not_lt] using hi
      rcases hCases with hia | hbi
      · have h := ht.2.trans (hCut (show i + 1 ≤ a by omega))
        exact (not_lt_of_ge h) hMem.1
      · have h := lt_of_le_of_lt (hCut hbi) ht.1
        exact (not_lt_of_ge hMem.2) h
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hAvoid
end ButterflyQueues.CycleMeasureWindow