module
public import ButterflyQueues.ClippedComparison
public import ButterflyQueues.BypassFiniteStationaryLimits
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.ClippedComparison
open ClippedPopulation

/-- A uniformly bounded comparison contribution suffices: it need not
converge jointly with either stationary queue population. -/
theorem mean_le_uniform_add {Ω Ξ B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (S : Measure B) [IsProbabilityMeasure S]
    (x a b : ℕ → Ω → ENNReal) (X : Ξ → ENNReal) (V : B → ENNReal)
    (hx : ∀ n, Measurable (x n)) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hX : Measurable X) (hV : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hOrder : ∀ n, ∀ᵐ ω ∂P, x n ω ≤ a n ω + b n ω)
    (hUniform : ∀ cap : NNReal, ∀ n, (∫ ω, clip cap (a n ω) ∂P) ≤ C)
    (hLimitX : ∀ cap : NNReal, Tendsto (fun n => ∫ ω, clip cap (x n ω) ∂P) atTop
      (𝓝 (∫ ξ, clip cap (X ξ) ∂Q)))
    (hLimitV : ∀ cap : NNReal, Tendsto (fun n => ∫ ω, clip cap (b n ω) ∂P) atTop
      (𝓝 (∫ β, clip cap (V β) ∂S))) :
    (∫⁻ ξ, X ξ ∂Q) ≤ ENNReal.ofReal C + ∫⁻ β, V β ∂S := by
  apply mean_le_of_clips Q hX
  intro cap
  have hn (n : ℕ) : (∫ ω, clip cap (x n ω) ∂P) ≤ C + ∫ ω, clip cap (b n ω) ∂P := by
    have hia : Integrable (fun ω => clip cap (a n ω)) P := clip_integrable P cap (ha n)
    have hib : Integrable (fun ω => clip cap (b n ω)) P := clip_integrable P cap (hb n)
    calc
      _ ≤ (∫ ω, clip cap (a n ω) ∂P) + ∫ ω, clip cap (b n ω) ∂P := by
        rw [← integral_add hia hib]
        exact integral_mono_ae (clip_integrable P cap (hx n)) (hia.add hib)
          ((hOrder n).mono (fun _ h => clip_le_add cap h))
      _ ≤ _ := add_le_add (hUniform cap n) le_rfl
  have hlim := le_of_tendsto_of_tendsto' (hLimitX cap)
    (tendsto_const_nhds.add (hLimitV cap)) hn
  calc
    ENNReal.ofReal (∫ ξ, clip cap (X ξ) ∂Q) ≤
        ENNReal.ofReal (C + ∫ β, clip cap (V β) ∂S) := ENNReal.ofReal_le_ofReal hlim
    _ = ENNReal.ofReal C + ENNReal.ofReal (∫ β, clip cap (V β) ∂S) :=
      ENNReal.ofReal_add hC (integral_nonneg (fun _ => clip_nonneg cap _))
    _ ≤ _ := add_le_add le_rfl (clip_mean_le_mean S cap hV)
end ButterflyQueues.ClippedComparison
