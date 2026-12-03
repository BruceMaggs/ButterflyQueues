module
public import ButterflyQueues.RoutingRate
public import ButterflyQueues.TwoSidedFifo

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter
open scoped Topology

namespace ButterflyQueues.BilateralRates

theorem average_add (f : ℕ → ℝ) (mean : ℝ)
    (h : Tendsto (fun n => f n / (n : ℝ)) atTop (𝓝 mean)) (k : ℕ) :
    Tendsto (fun n => f (n + k) / (n : ℝ)) atTop (𝓝 mean) := by
  have hIndex : Tendsto (fun n : ℕ => n + k) atTop atTop := tendsto_add_atTop_nat k
  have hRatio : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hZero : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hOne := (tendsto_const_nhds (x := (1 : ℝ))).add hZero
    simp only [add_zero] at hOne
    apply hOne.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Nat.cast_add, add_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hProduct := (h.comp hIndex).mul hRatio
  simp only [mul_one] at hProduct
  apply hProduct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (show n + k ≠ 0 by omega))

theorem average_sub (f : ℕ → ℝ) (mean : ℝ)
    (h : Tendsto (fun n => f n / (n : ℝ)) atTop (𝓝 mean)) (k : ℕ) :
    Tendsto (fun n => f (n - k) / (n : ℝ)) atTop (𝓝 mean) := by
  have hIndex : Tendsto (fun n : ℕ => n - k) atTop atTop := tendsto_sub_atTop_nat k
  have hRatio : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hZero : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hOne := (tendsto_const_nhds (x := (1 : ℝ))).sub hZero
    simp only [sub_zero] at hOne
    apply hOne.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Nat.cast_sub (by omega), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hProduct := (h.comp hIndex).mul hRatio
  simp only [mul_one] at hProduct
  apply hProduct.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (show n - k ≠ 0 by omega))

/-- A backward rate is unaffected by the integer chosen as label zero. -/
theorem past_average (arrival : ℤ → ℝ) (hOrdered : Monotone arrival) (mean : ℝ)
    (h : Tendsto (fun n : ℕ => arrival (-1 - (n : ℤ)) / (n : ℝ)) atTop (𝓝 mean))
    (i : ℤ) :
    Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ)) atTop (𝓝 mean) := by
  let k := i.natAbs + 1
  have hLower := average_add (fun n : ℕ => arrival (-1 - (n : ℤ))) mean h k
  have hUpper := average_sub (fun n : ℕ => arrival (-1 - (n : ℤ))) mean h k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
  · filter_upwards [eventually_ge_atTop k] with n hn
    apply div_le_div_of_nonneg_right (hOrdered ?_) (Nat.cast_nonneg n)
    have := Int.natCast_natAbs i
    dsimp [k]
    omega
  · filter_upwards [eventually_ge_atTop k] with n hn
    apply div_le_div_of_nonneg_right (hOrdered ?_) (Nat.cast_nonneg n)
    have hI : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
    dsimp [k] at hn ⊢
    omega

end ButterflyQueues.BilateralRates
