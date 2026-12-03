module
public import ButterflyQueues.TwoSidedFifo

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter
open scoped Topology BigOperators

namespace ButterflyQueues.Loynes

theorem pastSum_add_length (z : ℤ → ℝ) (i : ℤ) (n k : ℕ) :
    pastSum z i (n + k) = pastSum z i n + pastSum z (i - (n : ℤ)) k := by
  unfold pastSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

/-- Negative limiting net-input average implies sublinear workload in the past.
No independence, finite mean workload, or exponential-tail premise is needed. -/
theorem backwardWorkload_past_average (z : ℤ → ℝ) (i : ℤ) (mean : ℝ)
    (hMean : mean < 0)
    (hAverage : Tendsto (fun n => pastSum z i n / (n : ℝ)) atTop (𝓝 mean))
    (hStable : ∀ j, Tendsto (pastSum z j) atTop atBot) :
    Tendsto (fun n : ℕ => backwardWorkload z (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro lower hLower
    exact Eventually.of_forall (fun n => hLower.trans_le
      (div_nonneg (backwardWorkload_nonneg _ _ (pastSum_bounded _ _ (hStable _)))
        (Nat.cast_nonneg n)))
  · intro upper hUpper
    let slope := min (mean / 2) (mean + upper / 2)
    have hSlope : mean < slope := lt_min (by linarith) (by linarith)
    have hNeg : slope < 0 := (min_le_left _ _).trans_lt (by linarith)
    have hSmall : slope - mean < upper := by
      have := min_le_right (mean / 2) (mean + upper / 2)
      dsimp [slope]
      linarith
    obtain ⟨constant, _, hEnvelope⟩ := ButterflyQueues.arrival_linear_envelope
      (pastSum z i) mean slope hAverage hSlope
    have hBound (n : ℕ) : backwardWorkload z (i - (n : ℤ)) ≤
        constant + slope * (n : ℝ) - pastSum z i n := by
      apply ciSup_le
      intro k
      have h := hEnvelope (n + k)
      rw [pastSum_add_length] at h
      push_cast at h
      have hk : slope * (k : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hNeg.le (Nat.cast_nonneg k)
      linarith
    have hZero : Tendsto (fun n : ℕ => constant / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hLimit := (hZero.add_const slope).sub hAverage
    simp only [zero_add] at hLimit
    filter_upwards [(tendsto_order.mp hLimit).2 upper hSmall,
      eventually_gt_atTop (0 : ℕ)] with n hn hN
    have h := div_le_div_of_nonneg_right (hBound n) (Nat.cast_nonneg n)
    have hNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [sub_div, add_div, mul_div_cancel_right₀ _ hNe] at h
    exact h.trans_lt hn

end ButterflyQueues.Loynes
