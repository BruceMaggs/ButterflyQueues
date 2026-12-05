module
public import ButterflyQueues.DisjointRegionApproximation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section

namespace ButterflyQueues.EventuallyEqualLaws

/-- Almost-sure eventual equality transfers probabilities of every fixed
measurable observation event by bounded dominated convergence. -/
theorem probability_tendsto {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hEq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y ω)
    {s : Set E} (hs : MeasurableSet s) :
    Tendsto (fun n => P ((X n) ⁻¹' s)) atTop (𝓝 (P (Y ⁻¹' s))) := by
  let F (n : ℕ) : Ω → ℝ := ((X n) ⁻¹' s).indicator (fun _ => 1)
  let f : Ω → ℝ := (Y ⁻¹' s).indicator (fun _ => 1)
  have hLimit : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hEq] with ω hp
    have he : (fun n => F n ω) =ᶠ[atTop] fun _ => f ω := by
      filter_upwards [hp] with n hn
      by_cases hm : Y ω ∈ s <;> simp [F, f, hn, hm]
    exact tendsto_const_nhds.congr' he.symm
  have h := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : Ω => (1 : ℝ))
    (F := F) (f := f)
    (fun n => (measurable_const.indicator (hs.preimage (hX n))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall (fun ω => by
      dsimp [F]
      by_cases hp : X n ω ∈ s <;> simp [hp])) hLimit
  have hInt (n : ℕ) : (∫ ω, F n ω ∂P) = P.real ((X n) ⁻¹' s) := by
    simp only [F, integral_indicator_const _ (hs.preimage (hX n)), smul_eq_mul, mul_one]
  have hTarget : (∫ ω, f ω ∂P) = P.real (Y ⁻¹' s) := by
    simp only [f, integral_indicator_const _ (hs.preimage hY), smul_eq_mul, mul_one]
  simp_rw [hInt, hTarget] at h
  have hENN := ENNReal.continuous_ofReal.tendsto _ |>.comp h
  have hReal (t : Set Ω) : ENNReal.ofReal (P.real t) = P t :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  simpa only [Function.comp_def, hReal] using hENN

end ButterflyQueues.EventuallyEqualLaws
