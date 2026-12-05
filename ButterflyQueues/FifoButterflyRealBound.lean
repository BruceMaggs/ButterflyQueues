module
public import ButterflyQueues.CanonicalFifoButterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.CanonicalFifoButterfly
open Butterfly

theorem measurable_population {d : ℕ} (M : System d) (j : Fin d) (v : Address d) :
    Measurable (population M j v) := by
  unfold population
  exact ((measurable_from_nat : Measurable (fun n : ℕ => (n : ENNReal))).comp (Nat.measurable_ceil.comp
    ((measurable_pi_apply (j, (v, false))).comp (M.measurable_state 0)))).add
    ((measurable_from_nat : Measurable (fun n : ℕ => (n : ENNReal))).comp (Nat.measurable_ceil.comp
      ((measurable_pi_apply (j, (v, true))).comp (M.measurable_state 0))))
theorem population_ne_top {d : ℕ} (M : System d) (j : Fin d) (v : Address d) (sample : M.Sample) :
    population M j v sample ≠ ⊤ := by simp [population]

def bound (rate : NNReal) (p : unitInterval) : ℝ :=
  ((rate : ℝ) * (p : ℝ)) / (1 - (rate : ℝ) * (p : ℝ)) +
    ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))

theorem bound_nonneg (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : 0 ≤ bound rate p := by
  have h0 := QueueInput.port_load_lt_one (NNReal.coe_nonneg rate) p hLoad false
  have h1 := QueueInput.port_load_lt_one (NNReal.coe_nonneg rate) p hLoad true
  simp [QueueInput.portProbability] at h0 h1
  unfold bound
  exact add_nonneg (div_nonneg (mul_nonneg rate.coe_nonneg p.property.1) (by linarith))
    (div_nonneg (mul_nonneg rate.coe_nonneg (sub_nonneg.mpr p.property.2)) (by linarith))

theorem expected_ne_top (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (canonical k rate p hLoad) j v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (queue_size_bound k rate p hLoad j v)

theorem integrable_population (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    Integrable (fun sample => (population (canonical k rate p hLoad) j v sample).toReal)
      (canonical k rate p hLoad).measure :=
  integrable_toReal_of_lintegral_ne_top (measurable_population _ j v).aemeasurable
    (expected_ne_top k rate p hLoad j v)

theorem real_queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    (∫ sample, (population (canonical k rate p hLoad) j v sample).toReal
      ∂(canonical k rate p hLoad).measure) ≤ bound rate p := by
  rw [integral_toReal (measurable_population _ j v).aemeasurable
    (Eventually.of_forall (fun sample => lt_top_iff_ne_top.mpr (population_ne_top _ j v sample)))]
  exact ENNReal.toReal_le_of_le_ofReal (bound_nonneg rate p hLoad) (queue_size_bound k rate p hLoad j v)
end ButterflyQueues.CanonicalFifoButterfly
