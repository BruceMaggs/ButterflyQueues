module
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Multiset.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Set
open scoped BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualCounts

def backward (clock : ℕ → ℝ) (i : ℕ) : ℕ := by
  classical
  exact ((Finset.range i).filter (fun j => clock i - clock j < 1)).card

theorem backward_le (clock : ℕ → ℝ) (i : ℕ) : backward clock i ≤ i := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range i)

/-- At least k previous jobs are alive exactly when the kth previous
birth lies less than one virtual service unit in the past. -/
theorem le_backward_iff (clock : ℕ → ℝ) (hm : Monotone clock) (i k : ℕ) :
    k ≤ backward clock i ↔ k ≤ i ∧ clock i - clock (i - k) < 1 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp
  constructor
  · intro hCount
    have hki : k ≤ i := hCount.trans (backward_le clock i)
    refine ⟨hki, ?_⟩
    by_contra hSpan
    have hBound : clock (i - k) + 1 ≤ clock i := by linarith
    have hSubset : (Finset.range i).filter (fun j => clock i - clock j < 1) ⊆ Finset.Ico (i - k + 1) i := by
      intro j hj
      obtain ⟨hji, hNeighbor⟩ := Finset.mem_filter.mp hj
      have hji := Finset.mem_range.mp hji
      apply Finset.mem_Ico.mpr
      refine ⟨?_, hji⟩
      by_contra hBad
      have hjk : j ≤ i - k := by omega
      have hjTime := hm hjk
      linarith
    have hCard := Finset.card_le_card hSubset
    rw [Nat.card_Ico] at hCard
    change backward clock i ≤ i - (i - k + 1) at hCard
    omega
  · rintro ⟨hki, hSpan⟩
    have hSubset : Finset.Ico (i - k) i ⊆ (Finset.range i).filter (fun j => clock i - clock j < 1) := by
      intro j hj
      obtain ⟨hLower, hUpper⟩ := Finset.mem_Ico.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hUpper, ?_⟩
      have hjTime := hm hLower
      linarith
    have hCard := Finset.card_le_card hSubset
    rw [Nat.card_Ico] at hCard
    have hDiff : i - (i - k) = k := by omega
    simpa only [backward, hDiff] using hCard

def reflected (n : ℕ) (clock : ℕ → ℝ) (i : ℕ) : ℝ :=
  clock (n - 1) - clock (n - 1 - i)

theorem reflected_monotone (n : ℕ) (clock : ℕ → ℝ) (hm : Monotone clock) : Monotone (reflected n clock) := by
  intro i j hij
  apply sub_le_sub_left
  exact hm (Nat.sub_le_sub_left hij _)

def tailSet (n : ℕ) (clock : ℕ → ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => k ≤ backward clock i)

theorem tailSet_card_reflected (n : ℕ) (clock : ℕ → ℝ) (hm : Monotone clock) (k : ℕ) :
    (tailSet n clock k).card = (tailSet n (reflected n clock) k).card := by
  classical
  by_cases hk : k = 0
  · subst k
    simp [tailSet]
  let reflectIndex (i : ℕ) := n - 1 - i + k
  have hMember (i : ℕ) (hi : i < n) (hki : k ≤ i) :
      k ≤ backward clock i ↔ k ≤ backward (reflected n clock) (reflectIndex i) := by
    rw [le_backward_iff clock hm, le_backward_iff _ (reflected_monotone n clock hm)]
    have hIndices : n - 1 - reflectIndex i = i - k ∧
        n - 1 - (reflectIndex i - k) = i := by dsimp [reflectIndex]; omega
    simp only [reflected, hIndices.1, hIndices.2]
    have hkr : k ≤ reflectIndex i := by dsimp [reflectIndex]; omega
    constructor
    · rintro ⟨_, hSpan⟩
      exact ⟨hkr, by linarith⟩
    · rintro ⟨_, hSpan⟩
      exact ⟨hki, by linarith⟩
  apply Finset.card_bij (fun i _ => reflectIndex i)
  · intro i hi
    obtain ⟨hi, hCount⟩ := Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hi
    have hki := hCount.trans (backward_le clock i)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by dsimp [reflectIndex]; omega), (hMember i hin hki).mp hCount⟩
  · intro i hi j hj he
    have hin : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjn : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    dsimp [reflectIndex] at he
    omega
  · intro j hj
    obtain ⟨hj, hCount⟩ := Finset.mem_filter.mp hj
    have hjn := Finset.mem_range.mp hj
    have hkj := hCount.trans (backward_le (reflected n clock) j)
    have hir : reflectIndex j < n := by dsimp [reflectIndex]; omega
    have hkir : k ≤ reflectIndex j := by dsimp [reflectIndex]; omega
    have hInv : reflectIndex (reflectIndex j) = j := by dsimp [reflectIndex]; omega
    refine ⟨reflectIndex j, ?_, hInv⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hir, ?_⟩
    apply (hMember _ hir hkir).mpr
    rw [hInv]
    exact hCount

theorem exact_partition (n : ℕ) (clock : ℕ → ℝ) (k : ℕ) :
    ((Finset.range n).filter (fun i => backward clock i = k)).card +
      (tailSet n clock (k + 1)).card = (tailSet n clock k).card := by
  classical
  have hp := Finset.card_filter_add_card_filter_not (s := tailSet n clock k) (fun i => backward clock i = k)
  have hEq : (tailSet n clock k).filter (fun i => backward clock i = k) =
      (Finset.range n).filter (fun i => backward clock i = k) := by
    ext i
    simp only [tailSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, hk⟩, he⟩
      exact ⟨hi, he⟩
    · rintro ⟨hi, he⟩
      exact ⟨⟨hi, he.ge⟩, he⟩
  have hNe : (tailSet n clock k).filter (fun i => ¬ backward clock i = k) = tailSet n clock (k + 1) := by
    ext i
    simp only [tailSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, hk⟩, hNe⟩
      exact ⟨hi, Nat.succ_le_of_lt (lt_of_le_of_ne hk (Ne.symm hNe))⟩
    · rintro ⟨hi, hk⟩
      refine ⟨⟨hi, Nat.le_of_succ_le hk⟩, ?_⟩
      intro he
      rw [he] at hk
      exact Nat.not_succ_le_self _ hk
  rwa [hEq, hNe] at hp

theorem exact_card_reflected (n : ℕ) (clock : ℕ → ℝ) (hm : Monotone clock) (k : ℕ) :
    ((Finset.range n).filter (fun i => backward clock i = k)).card =
      ((Finset.range n).filter (fun i => backward (reflected n clock) i = k)).card := by
  classical
  have hFirst := exact_partition n clock k
  have hSecond := exact_partition n (reflected n clock) k
  rw [tailSet_card_reflected n clock hm k, tailSet_card_reflected n clock hm (k + 1)] at hFirst
  omega

def populations (n : ℕ) (clock : ℕ → ℝ) : Multiset ℕ := (Finset.range n).val.map (backward clock)

/-- The complete multiset of population factors is invariant under
virtual-time busy-period reflection, not just its total sum. -/
theorem populations_reflected (n : ℕ) (clock : ℕ → ℝ) (hm : Monotone clock) :
    populations n clock = populations n (reflected n clock) := by
  classical
  apply Multiset.ext.mpr
  intro k
  simp only [populations, Multiset.count_map, ← Finset.filter_val]
  change ((Finset.range n).filter (fun i => k = backward clock i)).card =
    ((Finset.range n).filter (fun i => k = backward (reflected n clock) i)).card
  simpa only [eq_comm] using exact_card_reflected n clock hm k

/-- The PS finite busy-period Jacobian weight is unchanged by reversal.
The initial root's zero backward count is assigned neutral factor one. -/
theorem product_reflected (n : ℕ) (clock : ℕ → ℝ) (hm : Monotone clock) :
    (∏ i ∈ Finset.range n, max 1 (backward clock i)) =
      ∏ i ∈ Finset.range n, max 1 (backward (reflected n clock) i) := by
  have h := congrArg (fun values : Multiset ℕ => (values.map (fun k => max 1 k)).prod)
    (populations_reflected n clock hm)
  simpa only [populations, Multiset.map_map, Function.comp_def, Finset.prod_map_val] using h
end ButterflyQueues.PSVirtualCounts