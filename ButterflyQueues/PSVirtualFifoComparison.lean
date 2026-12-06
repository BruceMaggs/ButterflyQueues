module
public import ButterflyQueues.PSVirtualLifetimes
public import ButterflyQueues.ServiceComparison
public import Mathlib.Order.Interval.Finset.Fin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualFifoComparison
open PSVirtualLifetimes

/-- Before the jth birth, only the preceding j jobs have received work. -/
theorem arrival_le_rank {n : ℕ} {births : Fin n → ℝ}
    (hBirths : Monotone births) (j : Fin n) : arrival births j ≤ (j.val : ℝ) := by
  classical
  have hTerm (k : Fin n) : clip (births j - births k) ≤ if k < j then (1 : ℝ) else 0 := by
    split_ifs with hkj
    · exact clip_le_one _
    · have h := hBirths (le_of_not_gt hkj)
      simp only [clip, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]
      exact le_rfl
  calc
    _ ≤ ∑ k : Fin n, if k < j then (1 : ℝ) else 0 := Finset.sum_le_sum (fun k _ => hTerm k)
    _ = (j.val : ℝ) := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun k : Fin n => k < j) = Finset.Iio j := by ext k; simp
      rw [he]
      simp [Fin.card_Iio]

/-- By the ith completion, all jobs with earlier virtual births are complete. -/
theorem rank_le_departure {n : ℕ} {births : Fin n → ℝ}
    (hBirths : Monotone births) (i : Fin n) : (i.val : ℝ) + 1 ≤ departure births i := by
  classical
  have hTerm (k : Fin n) : (if k ≤ i then (1 : ℝ) else 0) ≤ clip (births i + 1 - births k) := by
    split_ifs with hki
    · have h := hBirths hki
      unfold clip
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    · exact clip_nonneg _
  calc
    _ = ∑ k : Fin n, if k ≤ i then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun k : Fin n => k ≤ i) = Finset.Iic i := by ext k; simp
      rw [he]
      simp [Fin.card_Iic]
    _ ≤ _ := Finset.sum_le_sum (fun k _ => hTerm k)

/-- Concrete FIFO comparison for the finite virtual-time PS construction.
The PS departure times are those used by the stationary marked-path model;
no abstract service-feasibility assumption is supplied to this theorem. -/
theorem fifo_departure_le {n : ℕ} {births : Fin n → ℝ}
    (hBirths : Monotone births) (arrivals : ℕ → ℝ)
    (hArrivals : ∀ j : Fin n, arrivals j.val = arrival births j) (i : Fin n) :
    fifoDeparture arrivals i.val ≤ departure births i := by
  apply fifoDeparture_le_deadline
  intro j hj
  let k : Fin n := ⟨j, lt_of_le_of_lt hj i.isLt⟩
  have ha : arrivals j ≤ (j : ℝ) := by
    rw [hArrivals k]
    exact arrival_le_rank hBirths k
  have hm : max (arrivals j) 0 ≤ (j : ℝ) := max_le ha (Nat.cast_nonneg j)
  have hd := rank_le_departure hBirths i
  linarith
end ButterflyQueues.PSVirtualFifoComparison
