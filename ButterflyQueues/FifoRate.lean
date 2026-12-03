module
public import ButterflyQueues.Loynes
public import ButterflyQueues.Fifo

set_option linter.style.header false
@[expose] public section
open Filter
open scoped Topology

namespace ButterflyQueues

/-- Net work between successive arrivals to a unit-work output queue. -/
def unitWorkNetInput (arrival : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - (arrival (n + 1) - arrival n)

theorem forwardSum_unitWorkNetInput (arrival : ℕ → ℝ) (n : ℕ) :
    Loynes.forwardSum (unitWorkNetInput arrival) n = (n : ℝ) + arrival 0 - arrival n := by
  induction n with
  | zero => simp [Loynes.forwardSum]
  | succ n ih =>
      simp only [Loynes.forwardSum, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      simp only [unitWorkNetInput, Nat.cast_add, Nat.cast_one]
      ring

/-- A long-run mean gap greater than unit service implies negative forward
drift, without an independence assumption on the gaps. -/
theorem unitWork_forward_drift (arrival : ℕ → ℝ) (mean : ℝ) (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (Loynes.forwardSum (unitWorkNetInput arrival)) atTop atBot := by
  have hFirst : Tendsto (fun n : ℕ => arrival 0 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hLimit := ((tendsto_const_nhds (x := (1 : ℝ))).add hFirst).sub hMean
  simp only [add_zero] at hLimit
  apply Loynes.drift_of_negative_average _ (1 - mean) (by linarith)
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [forwardSum_unitWorkNetInput, sub_div, add_div,
    div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]

theorem fifoDeparture_ge_arrival (arrival : ℕ → ℝ) (n : ℕ) :
    arrival n + 1 ≤ fifoDeparture arrival n := by
  cases n with
  | zero => simpa only [fifoDeparture_zero] using
      (add_le_add (le_max_left (arrival 0) 0) (le_refl (1 : ℝ)))
  | succ n => simpa only [fifoDeparture_succ] using
      (add_le_add (le_max_left (arrival (n + 1)) (fifoDeparture arrival n))
        (le_refl (1 : ℝ)))

theorem fifoDeparture_linear_bound (arrival : ℕ → ℝ) (slope constant : ℝ)
    (hSlope : 1 ≤ slope) (hConstant : 0 ≤ constant)
    (hArrival : ∀ n, arrival n ≤ constant + slope * (n : ℝ)) (n : ℕ) :
    fifoDeparture arrival n ≤ constant + slope * (n : ℝ) + 1 := by
  induction n with
  | zero =>
      rw [fifoDeparture_zero]
      have hA := hArrival 0
      simp only [Nat.cast_zero, mul_zero, add_zero] at hA ⊢
      exact add_le_add (max_le hA hConstant) le_rfl
  | succ n ih =>
      rw [fifoDeparture_succ]
      apply add_le_add _ le_rfl
      apply max_le (hArrival (n + 1))
      push_cast
      nlinarith

/-- A long-run interarrival time gives a global linear arrival-time envelope
with any strictly larger slope. No independence or stationarity is needed. -/
theorem arrival_linear_envelope (arrival : ℕ → ℝ) (mean slope : ℝ)
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean))
    (hSlope : mean < slope) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ n, arrival n ≤ constant + slope * (n : ℝ) := by
  have hAverage : Tendsto (fun n => (arrival n - slope * (n : ℝ)) / (n : ℝ))
      atTop (𝓝 (mean - slope)) := by
    apply (hMean.sub tendsto_const_nhds).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp only [sub_div, mul_div_cancel_right₀ slope hN]
  have hDrift := Loynes.drift_of_negative_average _ _ (sub_neg.mpr hSlope) hAverage
  obtain ⟨constant, hConstant⟩ := bddAbove_range_of_tendsto_atTop_atBot hDrift
  refine ⟨max constant 0, le_max_right _ _, fun n => ?_⟩
  have hBound := hConstant (Set.mem_range_self n)
  have hC := le_max_left constant 0
  linarith

/-- A stable unit-work FIFO queue preserves the long-run arrival rate.
The input may be a dependent G/G/1 arrival stream. -/
theorem fifoDeparture_average (arrival : ℕ → ℝ) (mean : ℝ)
    (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n => fifoDeparture arrival n / (n : ℝ)) atTop (𝓝 mean) := by
  apply tendsto_order.mpr
  constructor
  · intro lower hLower
    filter_upwards [(tendsto_order.mp hMean).1 lower hLower,
      eventually_gt_atTop (0 : ℕ)] with n hn hN
    have hArrival := fifoDeparture_ge_arrival arrival n
    have hPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hN
    exact hn.trans_le (div_le_div_of_nonneg_right (by linarith) hPos.le)
  · intro upper hUpper
    let slope := (mean + upper) / 2
    have hSlope : mean < slope := by dsimp [slope]; linarith
    have hSlopeUpper : slope < upper := by dsimp [slope]; linarith
    obtain ⟨constant, hConstant, hEnvelope⟩ :=
      arrival_linear_envelope arrival mean slope hMean hSlope
    have hBound := fifoDeparture_linear_bound arrival slope constant
      (by linarith) hConstant hEnvelope
    have hSmall : Tendsto (fun n : ℕ => (constant + 1) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.mp hSmall).2 (upper - slope) (by linarith),
      eventually_gt_atTop (0 : ℕ)] with n hn hN
    have hPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hN
    have hDivide := div_le_div_of_nonneg_right (hBound n) hPos.le
    have hEq : (constant + slope * (n : ℝ) + 1) / (n : ℝ) =
        slope + (constant + 1) / (n : ℝ) := by
      rw [show constant + slope * (n : ℝ) + 1 =
        slope * (n : ℝ) + (constant + 1) by ac_rfl,
        add_div, mul_div_cancel_right₀ slope hPos.ne']
    rw [hEq] at hDivide
    exact hDivide.trans_lt (by linarith only [hn])

end ButterflyQueues
