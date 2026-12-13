module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option linter.style.header false
@[expose] public section
namespace ButterflyQueues.SlottedMeanBounds

/-- Subtract adjacent prefix bounds. The lower comparison is essential:
using only two upper bounds would not bound their difference. -/
theorem downstream_delay {earlyPrevious earlyNext slottedPrevious slottedNext δ τ : ℝ}
    (hContinuous : earlyNext - earlyPrevious ≤ δ)
    (hUpper : slottedNext ≤ earlyNext + 3 * τ / 2)
    (hLower : earlyPrevious + τ / 2 ≤ slottedPrevious) :
    slottedNext - slottedPrevious ≤ δ + τ := by linarith

 theorem first_delay {continuous slotted δ τ : ℝ}
    (hContinuous : continuous ≤ δ)
    (hUpper : slotted ≤ continuous + 3 * τ / 2) :
    slotted ≤ δ + 3 * τ / 2 := by linarith

/-- Adding the average initial synchronization time to the batch-arrival
comparison yields the asynchronous-generation comparison of thesis p. 87. -/
theorem asynchronous_comparison {continuous batch asynchronous τ : ℝ}
    (hLower : continuous ≤ batch) (hUpper : batch ≤ continuous + τ)
    (hSync : asynchronous = batch + τ / 2) :
    continuous + τ / 2 ≤ asynchronous ∧ asynchronous ≤ continuous + 3 * τ / 2 := by
  constructor <;> linarith

/-- Little's law converts the first-level delay estimate into a population
estimate. The identity is an explicit input, not a substitute for proving
Little's law for the constructed slotted process. -/
theorem first_population {rate δ τ meanDelay meanPopulation : ℝ}
    (hr : 0 ≤ rate) (hDelay : meanDelay ≤ δ + 3 * τ / 2)
    (hLittle : meanPopulation = rate * meanDelay) :
    meanPopulation ≤ rate * δ + 3 * rate * τ / 2 := by
  rw [hLittle]
  calc
    rate * meanDelay ≤ rate * (δ + 3 * τ / 2) := mul_le_mul_of_nonneg_left hDelay hr
    _ = _ := by ring

 theorem downstream_population {rate δ τ meanDelay meanPopulation : ℝ}
    (hr : 0 ≤ rate) (hDelay : meanDelay ≤ δ + τ)
    (hLittle : meanPopulation = rate * meanDelay) :
    meanPopulation ≤ rate * δ + rate * τ := by
  rw [hLittle]
  calc
    rate * meanDelay ≤ rate * (δ + τ) := mul_le_mul_of_nonneg_left hDelay hr
    _ = _ := by ring

/-- A dimension-independent population sandwich transfers to stationary
means once convergence of the expectations has been established. -/
theorem population_sandwich {continuous batch influx : ℝ}
    (hLower : continuous ≤ batch) (hUpper : batch ≤ continuous + influx)
    {rate τ continuousDelay batchDelay : ℝ}
    (hr : 0 < rate) (hIn : influx = rate * τ)
    (hContinuous : continuous = rate * continuousDelay)
    (hBatch : batch = rate * batchDelay) :
    continuousDelay ≤ batchDelay ∧ batchDelay ≤ continuousDelay + τ := by
  constructor
  · exact (mul_le_mul_iff_right₀ hr).mp (by simpa [hContinuous, hBatch] using hLower)
  · apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith

/-- Section 5's complete subtraction step, with the stationary prefix
comparison and Little identity kept explicit as application obligations. -/
theorem paper_queue_bound (continuous slotted population : ℕ → ℝ)
    {rate δ τ : ℝ} (hr : 0 ≤ rate) (ht : 0 ≤ τ)
    (hZero : continuous 0 = 0) (hSlotZero : slotted 0 = 0)
    (hLevel : ∀ n, continuous (n + 1) - continuous n ≤ δ)
    (hCompare : ∀ n, 0 < n → continuous n + τ / 2 ≤ slotted n ∧
      slotted n ≤ continuous n + 3 * τ / 2)
    (hLittle : ∀ n, population n = rate * (slotted (n + 1) - slotted n)) (n : ℕ) :
    population n ≤ rate * δ + 3 * rate * τ / 2 := by
  cases n with
  | zero =>
    have hT : continuous 1 ≤ δ := by simpa [hZero] using hLevel 0
    have hD := first_delay hT (hCompare 1 (by omega)).2
    apply first_population hr (meanDelay := slotted 1) hD
    simpa [hSlotZero] using hLittle 0
  | succ n =>
    have hD := downstream_delay (hLevel (n + 1))
      (hCompare (n + 1 + 1) (by omega)).2 (hCompare (n + 1) (by omega)).1
    have hP := downstream_population hr hD (hLittle (n + 1))
    have hm : 0 ≤ rate * τ := mul_nonneg hr ht
    linarith

end ButterflyQueues.SlottedMeanBounds


