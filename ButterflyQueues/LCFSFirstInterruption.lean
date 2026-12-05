module
public import ButterflyQueues.LCFSInterruptionInput
public import ButterflyQueues.EquilibriumExponential
public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace ButterflyQueues.LCFSFirstInterruption

/-- First interruption in a job's own service clock; one means that the
job's unit of service finishes before any interruption. -/
def first : ℕ → (ℕ → unitInterval) → unitInterval
  | 0, _ => 1
  | n + 1, marks => min (marks n) (first n marks)

def observe (sample : ℕ × (ℕ → unitInterval)) : unitInterval := first sample.1 sample.2

theorem measurable_first (n : ℕ) : Measurable (first n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (measurable_pi_apply n).min ih

theorem measurable_observe : Measurable observe :=
  measurable_from_prod_countable_right measurable_first

theorem lt_first_iff (n : ℕ) (marks : ℕ → unitInterval) (t : unitInterval) (ht : t < 1) :
    t < first n marks ↔ ∀ i < n, t < marks i := by
  induction n with
  | zero => simp [first, ht]
  | succ n ih =>
    rw [first, lt_min_iff, ih]
    constructor
    · rintro ⟨hLast, hBefore⟩ i hi
      by_cases h : i < n
      · exact hBefore i h
      · have : i = n := by omega
        simpa only [this] using hLast
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem count_zero_iff (sample : ℕ × (ℕ → unitInterval)) (t : unitInterval) (ht : t < 1) :
    PoissonCloud.count (Set.Iic t) sample = 0 ↔ t < observe sample := by
  classical
  rw [observe, lt_first_iff _ _ _ ht]
  simp only [PoissonCloud.count, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h i hi
    have hI := h (⟨i, hi⟩ : Fin sample.1)
    by_contra hNot
    simp only [Set.mem_Iic, le_of_not_gt hNot, ↓reduceIte] at hI
    omega
  · intro h i
    simp only [Set.mem_Iic, not_le.mpr (h i i.isLt), ↓reduceIte]

/-- The actual Poisson-count/uniform-mark cloud has the exponential
no-interruption probability on every initial segment of own service. -/
theorem first_survival (rate : ℝ≥0) (t : unitInterval) (ht : t < 1) :
    (PoissonCloud.law rate (volume : Measure unitInterval)).real
      {sample | t < observe sample} = Real.exp (-(rate : ℝ) * (t : ℝ)) := by
  have hSet : MeasurableSet {sample | t < observe sample} :=
    measurableSet_lt measurable_const measurable_observe
  have hIndicator : (fun sample : ℕ × (ℕ → unitInterval) => (0 : ℝ) ^ PoissonCloud.count (Set.Iic t) sample) =
      {sample | t < observe sample}.indicator (fun _ => (1 : ℝ)) := by
    funext sample
    rw [zero_pow_eq]
    by_cases hCount : PoissonCloud.count (Set.Iic t) sample = 0
    · simp [hCount, (count_zero_iff sample t ht).mp hCount]
    · simp [hCount, (count_zero_iff sample t ht).not.mp hCount]
  have hLaw := PoissonCloud.count_generating_function rate (volume : Measure unitInterval)
    (s := Set.Iic t) measurableSet_Iic (z := 0) le_rfl zero_le_one
  have hIntegral : (∫ sample : ℕ × (ℕ → unitInterval),
      {sample | t < observe sample}.indicator (fun _ => (1 : ℝ)) sample
      ∂PoissonCloud.law rate (volume : Measure unitInterval)) =
        (PoissonCloud.law rate (volume : Measure unitInterval)).real {sample | t < observe sample} :=
    integral_indicator_one hSet
  rw [hIndicator, hIntegral] at hLaw
  have hVolume : (volume : Measure unitInterval).real (Set.Iic t) = (t : ℝ) := by
    change (volume (Set.Iic t)).toReal = _
    rw [unitInterval.volume_Iic, ENNReal.toReal_ofReal t.property.1]
  rw [hVolume] at hLaw
  convert hLaw using 1
  congr 1
  ring

/-- The sampler's first service-clock interruption agrees with the
external exponential interarrival clock up to the unit service boundary. -/
theorem first_survival_eq_external_gap {rate : ℝ≥0} (hr : 0 < rate)
    (t : unitInterval) (ht : t < 1) :
    (PoissonCloud.law rate (volume : Measure unitInterval)).real {sample | t < observe sample} =
      (EquilibriumExponential.gapMeasure rate).real {gap : ℝ≥0 | (t : ℝ) < gap} := by
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have hGap : (EquilibriumExponential.gapMeasure rate).real {gap : ℝ≥0 | (t : ℝ) < gap} =
      (expMeasure (rate : ℝ)).real (Set.Ioi (t : ℝ)) := by
    have hMap := congrArg (fun μ : Measure ℝ => μ (Set.Ioi (t : ℝ)))
      (EquilibriumExponential.gapMeasure_map_coe hr)
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi] at hMap
    exact congrArg ENNReal.toReal hMap
  rw [first_survival rate t ht, hGap, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq (show (0 : ℝ) < rate from hr),
    ite_eq_left t.property.1]
  simp only [neg_mul]
  ring

theorem job_first_survival (rate : ℝ≥0) (job : ℕ) (t : unitInterval) (ht : t < 1) :
    (LCFSBusyLaw.law rate).real
      {sample | t < first (sample.1 (job : ℤ)) (sample.2 job)} = Real.exp (-(rate : ℝ) * (t : ℝ)) := by
  have hSet : MeasurableSet {sample : ℕ × (ℕ → unitInterval) | t < observe sample} :=
    measurableSet_lt measurable_const measurable_observe
  have hMap := (LCFSInterruptionInput.local_cloud_preserving rate job).measure_preimage hSet.nullMeasurableSet
  have hReal := congrArg ENNReal.toReal hMap
  exact hReal.trans (first_survival rate t ht)

end ButterflyQueues.LCFSFirstInterruption
