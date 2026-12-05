module
public import ButterflyQueues.ClippedPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.ClippedComparison
open ClippedPopulation

theorem clip_mean_le_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (cap : NNReal) {f : Ω → ENNReal} (hf : Measurable f) :
    ENNReal.ofReal (∫ ω, clip cap (f ω) ∂P) ≤ ∫⁻ ω, f ω ∂P := by
  rw [clip_integral P cap hf]
  exact lintegral_mono (fun _ => min_le_left _ _)

/-- A finite population comparison transfers to separate stationary
laws through bounded observations, without assuming integrability or
a common joint stationary limit. -/
theorem mean_le_add {Ω Ξ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (R : Measure A) [IsProbabilityMeasure R] (S : Measure B) [IsProbabilityMeasure S]
    (x a b : ℕ → Ω → ENNReal) (X : Ξ → ENNReal) (U : A → ENNReal) (V : B → ENNReal)
    (hx : ∀ n, Measurable (x n)) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (hOrder : ∀ n, ∀ᵐ ω ∂P, x n ω ≤ a n ω + b n ω)
    (hLimitX : ∀ cap : NNReal, Tendsto (fun n => ∫ ω, clip cap (x n ω) ∂P) atTop
      (𝓝 (∫ ξ, clip cap (X ξ) ∂Q)))
    (hLimitU : ∀ cap : NNReal, Tendsto (fun n => ∫ ω, clip cap (a n ω) ∂P) atTop
      (𝓝 (∫ α, clip cap (U α) ∂R)))
    (hLimitV : ∀ cap : NNReal, Tendsto (fun n => ∫ ω, clip cap (b n ω) ∂P) atTop
      (𝓝 (∫ β, clip cap (V β) ∂S))) :
    (∫⁻ ξ, X ξ ∂Q) ≤ (∫⁻ α, U α ∂R) + ∫⁻ β, V β ∂S := by
  apply mean_le_of_clips Q hX
  intro cap
  have hFiniteOrder (n : ℕ) : (∫ ω, clip cap (x n ω) ∂P) ≤
      (∫ ω, clip cap (a n ω) ∂P) + ∫ ω, clip cap (b n ω) ∂P := by
    have hix : Integrable (fun ω => clip cap (x n ω)) P := clip_integrable P cap (hx n)
    have hia : Integrable (fun ω => clip cap (a n ω)) P := clip_integrable P cap (ha n)
    have hib : Integrable (fun ω => clip cap (b n ω)) P := clip_integrable P cap (hb n)
    rw [← integral_add hia hib]
    exact integral_mono_ae hix (hia.add hib) ((hOrder n).mono (fun _ h => clip_le_add cap h))
  have hLimitOrder := le_of_tendsto_of_tendsto' (hLimitX cap) ((hLimitU cap).add (hLimitV cap)) hFiniteOrder
  have hUpos : 0 ≤ ∫ α, clip cap (U α) ∂R := integral_nonneg (fun _ => clip_nonneg cap _)
  have hVpos : 0 ≤ ∫ β, clip cap (V β) ∂S := integral_nonneg (fun _ => clip_nonneg cap _)
  calc
    ENNReal.ofReal (∫ ξ, clip cap (X ξ) ∂Q) ≤
        ENNReal.ofReal ((∫ α, clip cap (U α) ∂R) + ∫ β, clip cap (V β) ∂S) :=
      ENNReal.ofReal_le_ofReal hLimitOrder
    _ = ENNReal.ofReal (∫ α, clip cap (U α) ∂R) + ENNReal.ofReal (∫ β, clip cap (V β) ∂S) :=
      ENNReal.ofReal_add hUpos hVpos
    _ ≤ _ := add_le_add (clip_mean_le_mean R cap hU) (clip_mean_le_mean S cap hV)
end ButterflyQueues.ClippedComparison
