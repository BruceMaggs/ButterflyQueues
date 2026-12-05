module
public import ButterflyQueues.EventuallyEqualLaws
public import Mathlib.Probability.IdentDistrib
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ButterflyQueues.BoundedCouplingExpectations

/-- Bounded observations transfer through exact eventual coupling even
when the stationary comparison variable changes with time. -/
theorem integral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ)
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (K : ℝ) (hBoundX : ∀ n, ∀ᵐ ω ∂P, ‖X n ω‖ ≤ K)
    (hBoundY : ∀ n, ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ K)
    (hEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y n ω)
    (c : ℝ) (hMean : ∀ n, (∫ ω, Y n ω ∂P) = c) :
    Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 c) := by
  have hIntX (n : ℕ) : Integrable (X n) P :=
    (integrable_const K).mono' (hX n).aestronglyMeasurable (hBoundX n)
  have hIntY (n : ℕ) : Integrable (Y n) P :=
    (integrable_const K).mono' (hY n).aestronglyMeasurable (hBoundY n)
  have hLim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω - Y n ω) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hEq] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    simp only [hn, sub_self]
  have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : Ω => 2 * K)
    (F := fun n ω => X n ω - Y n ω) (f := fun _ => (0 : ℝ))
    (fun n => ((hX n).sub (hY n)).aestronglyMeasurable) (integrable_const _)
    (fun n => by
      filter_upwards [hBoundX n, hBoundY n] with ω hx hy
      exact (norm_sub_le _ _).trans (by linarith)) hLim
  simp_rw [integral_sub (hIntX _) (hIntY _), hMean, integral_zero] at h
  have hAdd := h.add (tendsto_const_nhds (x := c))
  simpa only [sub_add_cancel, zero_add] using hAdd

theorem observation_tendsto {Ω E Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Ξ] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ)
    (X Y : ℕ → Ω → E) (Z : Ξ → E)
    (hX : ∀ n, Measurable (X n))
    (hStationary : ∀ n, IdentDistrib (Y n) Z P Q)
    (hEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y n ω)
    (φ : E → ℝ) (hφ : Measurable φ) (K : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n => ∫ ω, φ (X n ω) ∂P) atTop (𝓝 (∫ ξ, φ (Z ξ) ∂Q)) := by
  apply integral_tendsto P (fun n ω => φ (X n ω)) (fun n ω => φ (Y n ω))
    (fun n => (hφ.comp (hX n)).aemeasurable)
    (fun n => hφ.comp_aemeasurable (hStationary n).aemeasurable_fst) K
    (fun n => Eventually.of_forall (fun ω => hBound _))
    (fun n => Eventually.of_forall (fun ω => hBound _)) ?_ _ ?_
  · filter_upwards [hEq] with ω hω
    filter_upwards [hω] with n hn
    exact congrArg φ hn
  · intro n
    exact ((hStationary n).comp hφ).integral_eq
end ButterflyQueues.BoundedCouplingExpectations
