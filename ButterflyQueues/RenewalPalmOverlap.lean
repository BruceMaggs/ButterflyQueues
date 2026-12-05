module
public import ButterflyQueues.LCFSStationaryPackets
public import Mathlib.Algebra.Order.Group.MinMax
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RenewalPalmOverlap
open BilateralRenewal

def cell (gaps : Gaps) (i : ℤ) : Set ℝ := Ico (anchor gaps i) (anchor gaps (i + 1))
def weight (gaps : Gaps) (i : ℤ) : ℝ≥0∞ := volume (cell gaps i ∩ Ico (-1) 0)
def overlap (gaps : Gaps) (i : ℤ) : ℝ≥0∞ :=
  volume (Ico 0 (roof gaps) ∩ Ico (anchor gaps i - 1) (anchor gaps i))

theorem exists_cell (gaps : Gaps)
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot) (t : ℝ) :
    ∃ i : ℤ, t ∈ cell gaps i := by
  obtain ⟨a, ha⟩ := (hPast.eventually (eventually_le_atBot t)).exists
  obtain ⟨b, hb⟩ := (hFuture.eventually (eventually_ge_atTop (t + 1))).exists
  have hBound : ∃ B : ℤ, ∀ z : ℤ, anchor gaps z ≤ t → z ≤ B := by
    refine ⟨(b : ℤ), ?_⟩
    intro z hz
    by_contra hn
    have ho := anchor_monotone gaps (show (b : ℤ) ≤ z by omega)
    linarith
  obtain ⟨i, hi, hMax⟩ := Int.exists_greatest_of_bdd hBound ⟨-(a : ℤ), ha⟩
  refine ⟨i, hi, ?_⟩
  by_contra hn
  have he := hMax (i + 1) (le_of_not_gt hn)
  omega

theorem cells_disjoint (gaps : Gaps) : Pairwise (fun i j : ℤ => Disjoint (cell gaps i) (cell gaps j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro t ⟨hi, hi'⟩ ⟨hj, hj'⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have ho := anchor_monotone gaps (show i + 1 ≤ j by omega)
    linarith
  · have ho := anchor_monotone gaps (show j + 1 ≤ i by omega)
    linarith

theorem cells_cover (gaps : Gaps)
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot) :
    (⋃ i : ℤ, cell gaps i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  obtain ⟨i, hi⟩ := exists_cell gaps hFuture hPast t
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- The renewal cells distribute exactly one unit of overlap mass
across the observation window, path by path. -/
theorem weights_sum (gaps : Gaps)
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hPast : Tendsto (fun n : ℕ => anchor gaps (-(n : ℤ))) atTop atBot) :
    (∑' i : ℤ, weight gaps i) = 1 := by
  have hm := Measure.restrict_iUnion (μ := (volume : Measure ℝ))
    (cells_disjoint gaps) (fun i => measurableSet_Ico (a := anchor gaps i) (b := anchor gaps (i + 1)))
  rw [cells_cover gaps hFuture hPast, Measure.restrict_univ] at hm
  have hs := congrArg (fun μ : Measure ℝ => μ (Ico (-1 : ℝ) 0)) hm
  rw [Measure.sum_apply _ measurableSet_Ico] at hs
  simp_rw [Measure.restrict_apply measurableSet_Ico] at hs
  simpa only [weight, cell, Set.inter_comm, Real.volume_Ico, sub_neg_eq_add, zero_add,
    ENNReal.ofReal_one] using hs.symm

theorem interval_overlap_translate (a b c d z : ℝ) :
    volume (Ico (a - z) (b - z) ∩ Ico (c - z) (d - z)) = volume (Ico a b ∩ Ico c d) := by
  simp only [Ico_inter_Ico, Real.volume_Ico, min_sub_sub_right, max_sub_sub_right]
  congr 1
  ring

theorem overlap_rebase (gaps : Gaps) (i : ℤ) : overlap gaps i = weight (LCFSRebase.rebase gaps i) (-i) := by
  have hOne : anchor gaps 1 = roof gaps := by
    simpa only [zero_add, anchor_zero, roof] using anchor_succ gaps 0
  have ht := interval_overlap_translate 0 (roof gaps) (anchor gaps i - 1) (anchor gaps i) (anchor gaps i)
  have hUnit : anchor gaps i - 1 - anchor gaps i = -1 := by ring
  simp only [zero_sub, sub_self, hUnit] at ht
  unfold weight cell
  rw [LCFSRebase.anchor_eq]
  dsimp only
  rw [neg_add_cancel, show -i + 1 + i = 1 by omega, anchor_zero, hOne]
  simpa only [overlap, zero_add, sub_eq_add_neg] using ht.symm

theorem measurable_weight (i : ℤ) : Measurable (fun gaps => weight gaps i) := by
  unfold weight cell
  simp only [Ico_inter_Ico, Real.volume_Ico]
  exact ENNReal.measurable_ofReal.comp
    (((measurable_anchor (i + 1)).min measurable_const).sub ((measurable_anchor i).max measurable_const))

theorem measurable_overlap (i : ℤ) : Measurable (fun gaps => overlap gaps i) := by
  unfold overlap
  simp only [Ico_inter_Ico, Real.volume_Ico]
  exact ENNReal.measurable_ofReal.comp
    ((measurable_roof.min (measurable_anchor i)).sub (measurable_const.max ((measurable_anchor i).sub_const 1)))
end ButterflyQueues.RenewalPalmOverlap
