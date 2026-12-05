module
public import ButterflyQueues.FifoPopulationPath
public import ButterflyQueues.PoissonFifoLimits
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.ClippedPopulation
open Butterfly PoissonFifoLimits

def clip (cap : NNReal) (x : ENNReal) : ℝ := (min x (cap : ENNReal)).toReal

theorem measurable_clip (cap : NNReal) : Measurable (clip cap) :=
  ENNReal.measurable_toReal.comp (measurable_id.min measurable_const)

theorem clip_nonneg (cap : NNReal) (x : ENNReal) : 0 ≤ clip cap x := ENNReal.toReal_nonneg

theorem clip_bound (cap : NNReal) (x : ENNReal) : ‖clip cap x‖ ≤ (cap : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg cap x)]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right x (cap : ENNReal))).trans_eq
    (ENNReal.coe_toReal cap)

theorem clip_mono (cap : NNReal) : Monotone (clip cap) := by
  intro x y hxy
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  exact min_le_min_right _ hxy

theorem min_add (cap a b : ENNReal) : min (a + b) cap ≤ min a cap + min b cap := by
  by_cases ha : a ≤ cap
  · rw [min_eq_left ha]
    by_cases hb : b ≤ cap
    · rw [min_eq_left hb]; exact min_le_left _ _
    · rw [min_eq_right (le_of_not_ge hb)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (by exact zero_le))
  · rw [min_eq_right (le_of_not_ge ha)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by exact zero_le))

theorem clip_add (cap : NNReal) (a b : ENNReal) : clip cap (a + b) ≤ clip cap a + clip cap b := by
  have ha : min a (cap : ENNReal) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have hb : min b (cap : ENNReal) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  change (min (a + b) (cap : ENNReal)).toReal ≤ (min a (cap : ENNReal)).toReal + (min b (cap : ENNReal)).toReal
  rw [← ENNReal.toReal_add ha hb]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hb⟩) (min_add _ _ _)

theorem clip_le_add (cap : NNReal) {x a b : ENNReal} (h : x ≤ a + b) :
    clip cap x ≤ clip cap a + clip cap b := (clip_mono cap h).trans (clip_add cap a b)

theorem clip_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (cap : NNReal) {f : Ω → ENNReal} (hf : Measurable f) : Integrable (clip cap ∘ f) P :=
  (integrable_const (cap : ℝ)).mono' ((measurable_clip cap).comp hf).aestronglyMeasurable
    (Eventually.of_forall (fun _ => clip_bound cap _))

theorem ofReal_clip (cap : NNReal) (x : ENNReal) :
    ENNReal.ofReal (clip cap x) = min x (cap : ENNReal) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem clip_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (cap : NNReal) {f : Ω → ENNReal} (hf : Measurable f) :
    ENNReal.ofReal (∫ ω, clip cap (f ω) ∂P) = ∫⁻ ω, min (f ω) (cap : ENNReal) ∂P := by
  have hi : Integrable (fun ω => clip cap (f ω)) P := clip_integrable P cap hf
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => clip_nonneg cap _))]
  exact lintegral_congr (fun _ => ofReal_clip cap _)

/-- Removing population cutoffs uses monotone convergence; finite
expectation is not assumed. -/
theorem mean_eq_iSup_clip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ENNReal} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂P) = ⨆ n : ℕ, ENNReal.ofReal (∫ ω, clip (n : NNReal) (f ω) ∂P) := by
  have hSup (x : ENNReal) : (⨆ n : ℕ, min x (n : ENNReal)) = x := by
    change (⨆ n : ℕ, x ⊓ (n : ENNReal)) = x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    (∫⁻ ω, f ω ∂P) = ∫⁻ ω, ⨆ n : ℕ, min (f ω) (n : ENNReal) ∂P := by simp only [hSup]
    _ = ⨆ n : ℕ, ∫⁻ ω, min (f ω) (n : ENNReal) ∂P :=
      lintegral_iSup (fun _ => hf.min measurable_const)
        (fun i j hij ω => min_le_min_left _ (by exact_mod_cast hij))
    _ = _ := by
      apply congrArg iSup
      funext n
      simpa only [ENNReal.coe_natCast] using (clip_integral P (n : NNReal) hf).symm

theorem mean_le_of_clips {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ENNReal} (hf : Measurable f) (bound : ENNReal)
    (hBound : ∀ cap : NNReal, ENNReal.ofReal (∫ ω, clip cap (f ω) ∂P) ≤ bound) :
    (∫⁻ ω, f ω ∂P) ≤ bound := by
  rw [mean_eq_iSup_clip P hf]
  exact iSup_le (fun n => hBound n)

def population {d : ℕ} (n : ℕ) (hn : n ≤ d) (state : Cube d) : ENNReal :=
  ∑ s : Fin n, ∑ v : Address d,
    (FifoPopulationAccounting.countOfWork (state ⟨s.val, by omega⟩ v false) +
      FifoPopulationAccounting.countOfWork (state ⟨s.val, by omega⟩ v true))

theorem measurable_population {d : ℕ} (n : ℕ) (hn : n ≤ d) : Measurable (population n hn) := by
  have hEval (s : Fin d) (v : Address d) (port : Bool) :
      Measurable (fun state : Cube d => FifoPopulationAccounting.countOfWork (state s v port)) :=
    FifoPopulationAccounting.measurable_countOfWork.comp
      ((measurable_pi_apply port).comp ((measurable_pi_apply v).comp (measurable_pi_apply s)))
  unfold population
  exact Finset.measurable_sum _ (fun s _ => Finset.measurable_sum _
    (fun v _ => (hEval ⟨s.val, by omega⟩ v false).add (hEval ⟨s.val, by omega⟩ v true)))

theorem physical_prefix {d : ℕ} (external : TailCoupling.Inputs d) (marks : Fin d → TailCoupling.Marks d)
    (hExternal : ∀ v, Monotone (external v) ∧ Tendsto (external v) atTop atTop)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ d) :
    FifoPrefixAccounting.prefixPopulation external marks t n hn =
      population n hn (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) (external, marks) t) :=
  FifoPopulationPath.prefix_eq_observation external marks hExternal hInfinite t ht n hn

theorem ordinary_limit (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (n : ℕ) (hn : n ≤ k + 1) (cap : NNReal) :
    Tendsto (fun j : ℕ => ∫ pair,
      clip cap (population n hn (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) pair (j : ℝ)))
        ∂((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
          (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 (∫ sample, clip cap (population n hn
        (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
        ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) :=
  PoissonFifoLimits.observation_limit k hr hp hp' hLoad (clip cap ∘ population n hn)
    ((measurable_clip cap).comp (measurable_population n hn)) cap (fun _ => clip_bound cap _)
end ButterflyQueues.ClippedPopulation
