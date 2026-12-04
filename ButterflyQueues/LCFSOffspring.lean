module
public import ButterflyQueues.IIDInput
public import ButterflyQueues.BilateralSelection
public import Mathlib.Probability.Distributions.Poisson.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal

namespace ButterflyQueues.LCFSOffspring

noncomputable def weight (rate : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / (n.factorial : ℝ)

theorem weighted_succ (rate : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * weight rate (n + 1) = (rate : ℝ) * weight rate n := by
  have hFact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [weight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem poisson_first_moment_sum (rate : ℝ≥0) : HasSum (fun n : ℕ => (n : ℝ) * weight rate n) (rate : ℝ) := by
  have hs := (hasSum_one_poissonMeasure rate).mul_left (rate : ℝ)
  have hTail : HasSum (fun n => ((n + 1 : ℕ) : ℝ) * weight rate (n + 1)) (rate : ℝ) := by
    convert hs using 1
    · funext n
      exact weighted_succ rate n
    · simp only [mul_one]
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero] using
    (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℝ) * weight rate n) 1).mp hTail

theorem poisson_first_moment_integrable (rate : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure rate) := by
  apply integrable_poissonMeasure_iff.mpr
  convert (poisson_first_moment_sum rate).summable using 1
  funext n
  simp only [Real.norm_natCast, weight]
  ring

theorem poisson_first_moment (rate : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonMeasure rate = (rate : ℝ) := by
  rw [integral_poissonMeasure]
  convert (poisson_first_moment_sum rate).tsum_eq using 1
  apply tsum_congr
  intro n
  simp only [weight, smul_eq_mul]
  ring

/-- Depth-first exploration: processing one job removes it from the pending
stack and adds its Poisson number of direct interruptions. -/
def pending (offspring : ℕ → ℕ) (n : ℕ) : ℤ :=
  1 + ∑ i ∈ Finset.range n, ((offspring i : ℤ) - 1)

theorem pending_zero (offspring : ℕ → ℕ) : pending offspring 0 = 1 := by simp [pending]

theorem pending_succ (offspring : ℕ → ℕ) (n : ℕ) :
    pending offspring (n + 1) = pending offspring n + (offspring n : ℤ) - 1 := by
  simp only [pending, Finset.sum_range_succ]
  ring

def Finite (offspring : ℕ → ℕ) : Prop := ∃ n, pending offspring n ≤ 0

noncomputable def stop (offspring : ℕ → ℕ) : ℕ := Nat.nth (fun n => pending offspring n ≤ 0) 0

theorem stop_spec (offspring : ℕ → ℕ) (h : Finite offspring) :
    0 < stop offspring ∧ pending offspring (stop offspring) = 0 ∧
      ∀ n < stop offspring, 0 < pending offspring n := by
  have hs : stop offspring = Nat.find h := Nat.nth_zero_of_exists h
  have hLe : pending offspring (stop offspring) ≤ 0 := hs ▸ Nat.find_spec h
  have hBefore : ∀ n < stop offspring, 0 < pending offspring n := by
    intro n hn
    rw [hs] at hn
    exact lt_of_not_ge (Nat.find_min h hn)
  have hPos : 0 < stop offspring := by
    by_contra hNot
    have hZero : stop offspring = 0 := by omega
    rw [hZero, pending_zero] at hLe
    omega
  have hPrev := hBefore (stop offspring - 1) (by omega)
  have hStep := pending_succ offspring (stop offspring - 1)
  have hIndex : stop offspring - 1 + 1 = stop offspring := by omega
  rw [hIndex] at hStep
  have hK : 0 ≤ (offspring (stop offspring - 1) : ℤ) := Int.natCast_nonneg _
  exact ⟨hPos, by omega, hBefore⟩

theorem measurable_pending (n : ℕ) : Measurable (fun offspring : ℕ → ℕ => pending offspring n) := by
  exact measurable_const.add (Finset.measurable_sum _ (fun i _ =>
    ((measurable_of_countable (fun k : ℕ => (k : ℤ))).comp (measurable_pi_apply i)).sub measurable_const))

theorem measurable_stop : Measurable stop :=
  BilateralSelection.measurable_nth _ (fun n => measurableSet_le (measurable_pending n) measurable_const) 0

theorem finite_of_drift (offspring : ℕ → ℕ)
    (hDrift : Tendsto (Loynes.forwardSum (fun k => (offspring k : ℝ) - 1)) atTop atBot) :
    Finite offspring := by
  obtain ⟨n, hn⟩ := ((tendsto_atBot.mp hDrift) (-1)).exists
  refine ⟨n, ?_⟩
  have hCast : (pending offspring n : ℝ) = 1 + Loynes.forwardSum (fun k => (offspring k : ℝ) - 1) n := by
    simp only [pending, Int.cast_add, Int.cast_one, Int.cast_sum, Int.cast_sub, Int.cast_natCast,
      Loynes.forwardSum]
  have hReal : (pending offspring n : ℝ) ≤ 0 := by linarith
  exact_mod_cast hReal

theorem ae_finite (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ sample ∂QueueInput.inputLaw (poissonMeasure rate),
      Finite (fun n : ℕ => sample (n : ℤ)) := by
  have hInt : Integrable (fun n : ℕ => (n : ℝ) - 1) (poissonMeasure rate) :=
    (poisson_first_moment_integrable rate).sub (integrable_const 1)
  have hMean : (∫ n : ℕ, (n : ℝ) - 1 ∂poissonMeasure rate) < 0 := by
    rw [integral_sub (poisson_first_moment_integrable rate) (integrable_const 1), poisson_first_moment]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using sub_neg.mpr hRate
  filter_upwards [QueueInput.observable_forward_drift (poissonMeasure rate)
    (fun n : ℕ => (n : ℝ) - 1) (measurable_of_countable _) hInt hMean] with sample hSample
  exact finite_of_drift _ hSample

end ButterflyQueues.LCFSOffspring
