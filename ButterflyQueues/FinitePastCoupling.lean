module
public import ButterflyQueues.Loynes

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.FinitePastCoupling

def truncated (z : ℤ → ℝ) (i : ℤ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (truncated z i n) (Loynes.pastSum z i (n + 1))

theorem truncated_nonneg (z : ℤ → ℝ) (i : ℤ) (n : ℕ) : 0 ≤ truncated z i n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem truncated_step (z : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    truncated z (i + 1) (n + 1) = max 0 (truncated z i n + z i) := by
  induction n with
  | zero => simp [truncated, Loynes.pastSum]
  | succ n ih =>
    change max (truncated z (i + 1) (n + 1)) (Loynes.pastSum z (i + 1) (n + 1 + 1)) = _
    rw [ih, Loynes.pastSum_succ]
    rw [truncated, ← max_add_add_right]
    exact max_assoc (0 : ℝ) _ _

theorem truncated_eq_workload (z : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    truncated z i n = Loynes.workload (fun k : ℕ => z (i - (n : ℤ) + (k : ℤ))) 0 n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := truncated_step z (i - 1) n
    rw [show i - 1 + 1 = i by omega] at h
    rw [h, ih]
    have hPrefix : (fun k : ℕ => z (i - 1 - (n : ℤ) + (k : ℤ))) =
        fun k : ℕ => z (i - ((n + 1 : ℕ) : ℤ) + (k : ℤ)) := by
      funext k
      congr 1
      omega
    rw [hPrefix]
    change max 0 (Loynes.workload _ 0 n + z (i - 1)) =
      max 0 (Loynes.workload _ 0 n + z (i - ((n + 1 : ℕ) : ℤ) + (n : ℤ)))
    rw [show i - ((n + 1 : ℕ) : ℤ) + (n : ℤ) = i - 1 by omega]

theorem pastSum_le_truncated (z : ℤ → ℝ) (i : ℤ) (n k : ℕ) (hk : k ≤ n) :
    Loynes.pastSum z i k ≤ truncated z i n := by
  induction n with
  | zero =>
    have hK : k = 0 := by omega
    subst k
    simp [truncated, Loynes.pastSum]
  | succ n ih =>
    by_cases h : k ≤ n
    · exact (ih h).trans (le_max_left _ _)
    · have : k = n + 1 := by omega
      subst k
      exact le_max_right _ _

theorem eventually_truncated_eq (z : ℤ → ℝ) (i : ℤ)
    (hDrift : Tendsto (Loynes.pastSum z i) atTop atBot) :
    ∀ᶠ n in atTop, truncated z i n = Loynes.backwardWorkload z i := by
  have hBound := Loynes.pastSum_bounded z i hDrift
  have hLe : ∀ n, truncated z i n ≤ Loynes.backwardWorkload z i := by
    intro n
    induction n with
    | zero => exact Loynes.backwardWorkload_nonneg z i hBound
    | succ n ih => exact max_le ih (le_ciSup hBound (n + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atBot.mp hDrift) 0)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply le_antisymm
  · exact hLe n
  · apply ciSup_le
    intro k
    by_cases hk : k ≤ n
    · exact pastSum_le_truncated z i n k hk
    · exact (hN k (by omega)).trans (truncated_nonneg z i n)

theorem forwardSum_window (z : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    Loynes.forwardSum (fun k : ℕ => z (i - (n : ℤ) + (k : ℤ))) n = Loynes.pastSum z i n := by
  unfold Loynes.forwardSum Loynes.pastSum
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hK := Finset.mem_range.mp hk
  congr 1
  omega

/-- A single finite lookback works for every initial workload in a bounded
set. The initial value may depend on the lookback and the input sample. -/
theorem eventually_forget_bounded_initial (z : ℤ → ℝ) (i : ℤ)
    (hDrift : Tendsto (Loynes.pastSum z i) atTop atBot) (bound : ℝ) :
    ∀ᶠ (n : ℕ) in atTop, ∀ initial : ℝ, 0 ≤ initial → initial ≤ bound →
      Loynes.workload (fun k : ℕ => z (i - (n : ℤ) + (k : ℤ))) initial n =
        Loynes.backwardWorkload z i := by
  filter_upwards [eventually_truncated_eq z i hDrift,
    (tendsto_atBot.mp hDrift) (-bound)] with n hEqual hSmall
  intro initial hInitial hBound
  rw [Loynes.workload_initial _ initial hInitial n, forwardSum_window,
    ← truncated_eq_workload, hEqual]
  apply max_eq_left
  have hNonneg := Loynes.backwardWorkload_nonneg z i (Loynes.pastSum_bounded z i hDrift)
  linarith

theorem eventually_forget_initial (z : ℤ → ℝ) (i : ℤ)
    (hDrift : Tendsto (Loynes.pastSum z i) atTop atBot) (initial : ℝ) (hInitial : 0 ≤ initial) :
    ∀ᶠ (n : ℕ) in atTop,
      Loynes.workload (fun k : ℕ => z (i - (n : ℤ) + (k : ℤ))) initial n =
        Loynes.backwardWorkload z i := by
  filter_upwards [eventually_forget_bounded_initial z i hDrift initial] with n hn
  exact hn initial hInitial le_rfl

/-- Finitely many queues and observation labels can be coupled with one
common finite lookback, uniformly over bounded finite initial workloads. -/
theorem eventually_forget_finite_family {ι : Type*} [Finite ι]
    (z : ι → ℤ → ℝ) (time : ι → ℤ) (bound : ι → ℝ)
    (hDrift : ∀ a, Tendsto (Loynes.pastSum (z a) (time a)) atTop atBot) :
    ∀ᶠ (n : ℕ) in atTop, ∀ a : ι, ∀ initial : ℝ, 0 ≤ initial → initial ≤ bound a →
      Loynes.workload (fun k : ℕ => z a (time a - (n : ℤ) + (k : ℤ))) initial n =
        Loynes.backwardWorkload (z a) (time a) := by
  exact Filter.eventually_all.mpr (fun a => eventually_forget_bounded_initial (z a) (time a) (hDrift a) (bound a))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Joint coupling, rather than separate marginal convergence, for a finite
collection of fixed-input queues. The inputs may be mutually dependent. -/
theorem finite_family_tendstoInDistribution {ι : Type*} [Fintype ι] [IsProbabilityMeasure μ]
    (z : Ω → ι → ℤ → ℝ) (time : ι → ℤ) (initial : Ω → ι → ℝ)
    (hZ : ∀ a i, Measurable (fun ω => z ω a i))
    (hInitial : ∀ a, Measurable (fun ω => initial ω a))
    (hNonneg : ∀ᵐ ω ∂μ, ∀ a, 0 ≤ initial ω a)
    (hDrift : ∀ᵐ ω ∂μ, ∀ a, Tendsto (Loynes.pastSum (z ω a) (time a)) atTop atBot) :
    TendstoInDistribution
      (fun n : ℕ => fun ω => fun a => Loynes.workload
        (fun k : ℕ => z ω a (time a - (n : ℤ) + (k : ℤ))) (initial ω a) n)
      atTop (fun ω => fun a => Loynes.backwardWorkload (z ω a) (time a)) (fun _ => μ) μ := by
  have hFinite (n : ℕ) : Measurable (fun ω => fun a => Loynes.workload
      (fun k : ℕ => z ω a (time a - (n : ℤ) + (k : ℤ))) (initial ω a) n) :=
    measurable_pi_iff.mpr (fun a => Loynes.measurable_workload _ _
      (fun k => hZ a (time a - (n : ℤ) + (k : ℤ))) (hInitial a) n)
  have hLimit : Measurable (fun ω => fun a => Loynes.backwardWorkload (z ω a) (time a)) :=
    measurable_pi_iff.mpr (fun a => Loynes.measurable_backwardWorkload _ (hZ a) (time a))
  apply tendstoInDistribution_of_ae_tendsto (fun n => (hFinite n).aemeasurable) hLimit.aemeasurable
  filter_upwards [hNonneg, hDrift] with ω hω hPast
  have h := eventually_forget_finite_family (z ω) time (initial ω) hPast
  have hEq : (fun n : ℕ => fun a => Loynes.workload
      (fun k : ℕ => z ω a (time a - (n : ℤ) + (k : ℤ))) (initial ω a) n) =ᶠ[atTop]
      fun _ => fun a => Loynes.backwardWorkload (z ω a) (time a) := by
    filter_upwards [h] with n hn
    funext a
    exact hn a (initial ω a) (hω a) le_rfl
  exact tendsto_const_nhds.congr' hEq.symm

end ButterflyQueues.FinitePastCoupling
