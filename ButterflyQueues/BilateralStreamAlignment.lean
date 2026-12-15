module
public import ButterflyQueues.MeasurableMerge
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
set_option linter.style.header false
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.BilateralStreamAlignment
open TwoSidedMerge

theorem exists_cut (s : Stream) (t : ℝ) :
    ∃ k : ℤ, t < s.time k ∧ ∀ i, t < s.time i → k ≤ i := by
  apply Int.exists_least_of_bdd
  · obtain ⟨k, hk⟩ := s.past t
    refine ⟨k, fun i hi => ?_⟩
    by_contra h
    have hm := s.ordered (show i ≤ k by omega)
    linarith
  · exact s.future t

/-- The first label strictly after a time cut, retaining all coincident
events on the left of that cut. -/
def cut (s : Stream) (t : ℝ) : ℤ := (exists_cut s t).choose

theorem cut_spec (s : Stream) (t : ℝ) :
    t < s.time (cut s t) ∧ ∀ i, t < s.time i → cut s t ≤ i :=
  (exists_cut s t).choose_spec

theorem cut_le_iff (s : Stream) (t : ℝ) (i : ℤ) : cut s t ≤ i ↔ t < s.time i := by
  constructor
  · intro h
    exact (cut_spec s t).1.trans_le (s.ordered h)
  · exact (cut_spec s t).2 i

theorem lt_cut_iff (s : Stream) (t : ℝ) (i : ℤ) : i < cut s t ↔ s.time i ≤ t := by
  rw [← not_le, cut_le_iff, not_lt]

theorem cut_eq_iff (s : Stream) (t : ℝ) (i : ℤ) :
    cut s t = i ↔ t < s.time i ∧ s.time (i - 1) ≤ t := by
  rw [← cut_le_iff, ← lt_cut_iff]
  omega

theorem measurable_cut {Ω : Type*} [MeasurableSpace Ω] (s : Ω → Stream)
    (hs : ∀ i, Measurable (fun sample => (s sample).time i)) (t : ℝ) :
    Measurable (fun sample => cut (s sample) t) := by
  apply measurable_to_countable'
  intro i
  have he : {sample | cut (s sample) t = i} =
      {sample | t < (s sample).time i} ∩ {sample | (s sample).time (i - 1) ≤ t} := by
    ext sample
    exact cut_eq_iff _ _ _
  change MeasurableSet {sample | cut (s sample) t = i}
  rw [he]
  exact (measurableSet_lt measurable_const (hs i)).inter
    (measurableSet_le (hs (i - 1)) measurable_const)

/-- Counts include multiplicity. No separation or absence of ties is
assumed, so this also applies to rounded slot-grid streams. -/
theorem countingMeasure_Ioc (s : Stream) (a b : ℝ) :
    countingMeasure s (Set.Ioc a b) = ((cut s b - cut s a).toNat : ENNReal) := by
  classical
  rw [countingMeasure, Measure.sum_apply _ measurableSet_Ioc]
  have hTerm (i : ℤ) : Measure.dirac (s.time i) (Set.Ioc a b) =
      if i ∈ Finset.Ico (cut s a) (cut s b) then (1 : ENNReal) else 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioc]
    simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply, Finset.mem_Ico,
      cut_le_iff, lt_cut_iff]
  simp_rw [hTerm]
  rw [tsum_eq_sum (s := Finset.Ico (cut s a) (cut s b))
    (fun i hi => ite_eq_right hi)]
  rw [Finset.sum_congr rfl (fun i hi => ite_eq_left hi)]
  simp [Int.card_Ico]

theorem cut_difference (s r : Stream) (h : countingMeasure s = countingMeasure r) (t : ℝ) :
    cut s t - cut s 0 = cut r t - cut r 0 := by
  have h₁ := congrArg (fun μ : Measure ℝ => μ (Set.Ioc 0 t)) h
  have h₂ := congrArg (fun μ : Measure ℝ => μ (Set.Ioc t 0)) h
  simp only [countingMeasure_Ioc, Nat.cast_inj] at h₁ h₂
  omega

def offset (s r : Stream) : ℤ := cut r 0 - cut s 0

theorem cut_translate (s r : Stream) (k : ℤ) (h t : ℝ)
    (hTime : ∀ i, r.time i = s.time (i + k) + h) :
    cut r t = cut s (t - h) - k := by
  apply (cut_eq_iff _ _ _).mpr
  constructor
  · rw [hTime, sub_add_cancel]
    have hs := (cut_spec s (t - h)).1
    linarith
  · rw [hTime]
    have he : cut s (t - h) - k - 1 + k = cut s (t - h) - 1 := by omega
    rw [he]
    have hs := (lt_cut_iff s (t - h) (cut s (t - h) - 1)).mp (by omega)
    linarith

/-- Equal point processes have the same chronological labels up to an
integer translation, even with repeated times. This supplies the alignment
needed when merging grid and asynchronous streams. -/
theorem time_eq_shift (s r : Stream) (h : countingMeasure s = countingMeasure r) (i : ℤ) :
    s.time i = r.time (i + offset s r) := by
  have ht (t : ℝ) : t < s.time i ↔ t < r.time (i + offset s r) := by
    rw [← cut_le_iff, ← cut_le_iff]
    have hd := cut_difference s r h t
    dsimp [offset]
    omega
  apply le_antisymm
  · by_contra hn
    have hh := (ht (r.time (i + offset s r))).mp (lt_of_not_ge hn)
    exact (lt_irrefl _ hh)
  · by_contra hn
    have hh := (ht (s.time i)).mpr (lt_of_not_ge hn)
    exact (lt_irrefl _ hh)

end ButterflyQueues.BilateralStreamAlignment
