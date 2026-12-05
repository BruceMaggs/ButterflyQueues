module
public import ButterflyQueues.LCFSEmptyDepartures
public import ButterflyQueues.TailCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.OrderedNatPoints
open FiniteCountingWindows

theorem count_lower {a : ℕ → ℝ} (ha : Monotone a) (k : ℕ) :
    (k + 1 : ℝ≥0∞) ≤ natMeasure a (Iic (a k)) := by
  unfold natMeasure
  rw [Measure.sum_apply _ measurableSet_Iic]
  have h := sum_le_tsum (f := fun n : ℕ => (Measure.dirac (a n)) (Iic (a k))) (Finset.range (k + 1))
  have hOne : ∀ n ∈ Finset.range (k + 1), (Measure.dirac (a n)) (Iic (a k)) = 1 := by
    intro n hn
    simp only [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply, mem_Iic,
      ha (show n ≤ k by have := Finset.mem_range.mp hn; omega), ite_true]
  simpa only [Finset.sum_congr rfl hOne, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using h

theorem count_upper {a : ℕ → ℝ} (ha : Monotone a) (t : ℝ) (k : ℕ) (ht : t < a k) :
    natMeasure a (Iic t) ≤ (k : ℝ≥0∞) := by
  unfold natMeasure
  rw [Measure.sum_apply _ measurableSet_Iic]
  rw [tsum_eq_sum (s := Finset.range k) (fun n hn => by
    have hkn : k ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    simp only [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply, mem_Iic,
      not_le.mpr (ht.trans_le (ha hkn)), ite_false])]
  calc
    _ ≤ ∑ n ∈ Finset.range k, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> simp
    _ = _ := by simp

/-- Chronological rank order is determined by point counts, allowing
simultaneous events and preserving their multiplicities. -/
theorem le_of_counts {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (h : ∀ t : ℝ, natMeasure b (Iic t) ≤ natMeasure a (Iic t)) (k : ℕ) : a k ≤ b k := by
  by_contra hk
  have hBad := (count_lower hb k).trans ((h (b k)).trans (count_upper ha (b k) k (lt_of_not_ge hk)))
  have hLt : (k : ℝ≥0∞) < (k + 1 : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self k
  exact not_le_of_gt hLt hBad

theorem eq_of_points_eq {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (h : natMeasure a = natMeasure b) : a = b := by
  funext k
  exact le_antisymm (le_of_counts ha hb (fun t => by rw [h]) k)
    (le_of_counts hb ha (fun t => by rw [h]) k)

def tailEquiv (u : ℕ) : ℕ ≃ {n : ℕ // u ≤ n} where
  toFun n := ⟨n + u, by omega⟩
  invFun n := n.1 - u
  left_inv n := by simp
  right_inv n := by apply Subtype.ext; dsimp; have := n.2; omega

theorem sum_tail (μ : ℕ → Measure ℝ) (u : ℕ) (hZero : ∀ n < u, μ n = 0) :
    Measure.sum μ = Measure.sum (fun n : ℕ => μ (n + u)) := by
  rw [← Measure.sum_add_sum_compl {n : ℕ | u ≤ n} μ]
  have hPrefix : (Measure.sum fun n : ↥({n : ℕ | u ≤ n}ᶜ) => μ n) = 0 := by
    apply Measure.sum_eq_zero.mpr
    intro n
    exact hZero n (by have := n.2; change ¬u ≤ n.1 at this; omega)
  rw [hPrefix, add_zero]
  exact (Measure.sum_comp_equiv (tailEquiv u) (fun n : {n : ℕ // u ≤ n} => μ n)).symm

theorem restrict_eq_tail {a : ℕ → ℝ} (ha : Monotone a) (t : ℝ) (u : ℕ)
    (hBefore : ∀ n < u, a n ≤ t) (hAfter : t < a u) :
    (natMeasure a).restrict (Ioi t) = natMeasure (TailCoupling.drop a u) := by
  rw [natMeasure, Measure.restrict_sum _ measurableSet_Ioi,
    sum_tail _ u (fun n hn => by
      rw [restrict_dirac' measurableSet_Ioi]
      simp only [mem_Ioi, not_lt.mpr (hBefore n hn), ite_false])]
  unfold natMeasure TailCoupling.drop
  apply congrArg Measure.sum
  funext n
  rw [restrict_dirac' measurableSet_Ioi]
  simp only [mem_Ioi, hAfter.trans_le (ha (show u ≤ n + u by omega)), ite_true]

/-- Exact equality of future point measures yields the finite-prefix
equivalence needed by the downstream merge and routing coupling. -/
theorem equivalent_of_future_eq {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (hFutureA : Tendsto a atTop atTop) (hFutureB : Tendsto b atTop atTop) (t : ℝ)
    (h : (natMeasure a).restrict (Ioi t) = (natMeasure b).restrict (Ioi t)) :
    TailCoupling.Equivalent a b := by
  have hA : ∃ n, t < a n := by
    obtain ⟨n, hn⟩ := (hFutureA.eventually (eventually_gt_atTop t)).exists
    exact ⟨n, hn⟩
  have hB : ∃ n, t < b n := by
    obtain ⟨n, hn⟩ := (hFutureB.eventually (eventually_gt_atTop t)).exists
    exact ⟨n, hn⟩
  let u := Nat.find hA
  let v := Nat.find hB
  have hAu : t < a u := Nat.find_spec hA
  have hBv : t < b v := Nat.find_spec hB
  have hAP : ∀ n < u, a n ≤ t := fun n hn => le_of_not_gt (Nat.find_min hA hn)
  have hBP : ∀ n < v, b n ≤ t := fun n hn => le_of_not_gt (Nat.find_min hB hn)
  rw [restrict_eq_tail ha t u hAP hAu, restrict_eq_tail hb t v hBP hBv] at h
  refine ⟨u, v, eq_of_points_eq ?_ ?_ h⟩
  · intro m n hmn; exact ha (Nat.add_le_add_right hmn u)
  · intro m n hmn; exact hb (Nat.add_le_add_right hmn v)
end ButterflyQueues.OrderedNatPoints
