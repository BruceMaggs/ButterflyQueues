module

public import ButterflyQueues.Loynes
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Bernoulli

set_option linter.style.header false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace ButterflyQueues.QueueInput

section IID

variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- Two-sided independent driving innovations. The origin is an arrival label,
not a uniformly sampled physical time. -/
noncomputable def inputLaw : Measure (ℤ → E) :=
  Measure.infinitePi (fun _ : ℤ => ν)

instance : IsProbabilityMeasure (inputLaw ν) := by
  unfold inputLaw
  infer_instance

theorem coordinate_preserving (i : ℤ) :
    MeasurePreserving (fun ω : ℤ → E => ω i) (inputLaw ν) ν :=
  measurePreserving_eval_infinitePi (fun _ : ℤ => ν) i

theorem observable_law (f : E → ℝ) (hf : Measurable f) (i : ℤ) :
    IdentDistrib (fun ω : ℤ → E => f (ω i)) f (inputLaw ν) ν := by
  have h : IdentDistrib (fun ω : ℤ → E => ω i) id (inputLaw ν) ν :=
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
      by simpa using (coordinate_preserving ν i).map_eq⟩
  exact h.comp hf

theorem observable_identDistrib (f : E → ℝ) (hf : Measurable f) (i j : ℤ) :
    IdentDistrib (fun ω : ℤ → E => f (ω i)) (fun ω => f (ω j))
      (inputLaw ν) (inputLaw ν) := by
  exact (observable_law ν f hf i).trans (observable_law ν f hf j).symm

theorem observable_independent (f : E → ℝ) (hf : Measurable f) :
    iIndepFun (fun i : ℤ => fun ω : ℤ → E => f (ω i)) (inputLaw ν) :=
  iIndepFun_infinitePi (fun _ => hf)

/-- A strong law along any injective sequence of input labels, including
forward and backward labels. -/
theorem observable_average (f : E → ℝ) (hf : Measurable f)
    (hInt : Integrable f ν) (index : ℕ → ℤ) (hIndex : Function.Injective index) :
    ∀ᵐ ω ∂inputLaw ν, Tendsto
      (fun n => Loynes.forwardSum (fun k => f (ω (index k))) n / (n : ℝ))
      atTop (𝓝 (∫ x, f x ∂ν)) := by
  have h := strong_law_ae_real (fun k (ω : ℤ → E) => f (ω (index k)))
    ((coordinate_preserving ν (index 0)).integrable_comp_of_integrable hInt)
    (fun i j hij => (observable_independent ν f hf).indepFun (fun h => hij (hIndex h)))
    (fun i => observable_identDistrib ν f hf (index i) (index 0))
  rw [(observable_law ν f hf (index 0)).integral_eq] at h
  exact h

theorem observable_stationary (f : E → ℝ) (hf : Measurable f) (shift : ℤ) :
    IdentDistrib (fun ω : ℤ → E => fun i : ℤ => f (ω (i + shift)))
      (fun ω => fun i : ℤ => f (ω i)) (inputLaw ν) (inputLaw ν) := by
  have hShift : MeasurePreserving (fun ω : ℤ → E => fun i : ℤ => ω (i + shift))
      (inputLaw ν) (inputLaw ν) := by
    refine ⟨by fun_prop, ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => ν) (fun a b h => add_right_cancel h)
  have hLaw : IdentDistrib (fun ω : ℤ → E => fun i : ℤ => ω (i + shift))
      id (inputLaw ν) (inputLaw ν) :=
    ⟨hShift.measurable.aemeasurable, measurable_id.aemeasurable,
      by simpa using hShift.map_eq⟩
  simpa only [Function.comp_def, id_eq] using
    hLaw.comp (measurable_pi_iff.mpr (fun i => hf.comp (measurable_pi_apply i)))

theorem observable_forward_drift (f : E → ℝ) (hf : Measurable f)
    (hInt : Integrable f ν) (hMean : (∫ x, f x ∂ν) < 0) :
    ∀ᵐ ω ∂inputLaw ν,
      Tendsto (Loynes.forwardSum (fun k => f (ω (k : ℤ)))) atTop atBot := by
  apply Loynes.forward_drift_of_iid
  · exact (coordinate_preserving ν 0).integrable_comp_of_integrable hInt
  · intro i j hij
    exact (observable_independent ν f hf).indepFun (by exact_mod_cast hij)
  · intro i
    exact observable_identDistrib ν f hf i 0
  · simp only [Nat.cast_zero]
    rw [(observable_law ν f hf 0).integral_eq]
    exact hMean

theorem observable_backward_drift (f : E → ℝ) (hf : Measurable f)
    (hInt : Integrable f ν) (hMean : (∫ x, f x ∂ν) < 0) :
    ∀ᵐ ω ∂inputLaw ν, ∀ time : ℤ,
      Tendsto (Loynes.pastSum (fun i => f (ω i)) time) atTop atBot := by
  rw [ae_all_iff]
  intro time
  change ∀ᵐ ω ∂inputLaw ν, Tendsto
    (Loynes.forwardSum (fun k => f (ω (time - 1 - (k : ℤ))))) atTop atBot
  apply Loynes.forward_drift_of_iid (fun k (ω : ℤ → E) => f (ω (time - 1 - (k : ℤ))))
  · exact (coordinate_preserving ν (time - 1 - (0 : ℕ))).integrable_comp_of_integrable hInt
  · intro i j hij
    exact (observable_independent ν f hf).indepFun (by omega)
  · intro i
    exact observable_identDistrib ν f hf _ _
  · rw [(observable_law ν f hf _).integral_eq]
    exact hMean

/-- All stochastic input hypotheses of the workload convergence theorem are
derived here from a concrete product law and a negative one-step mean. -/
theorem workload_converges (f : E → ℝ) (hf : Measurable f)
    (hInt : Integrable f ν) (hMean : (∫ x, f x ∂ν) < 0)
    (initial : (ℤ → E) → ℝ) (hInitial : Measurable initial)
    (hNonneg : ∀ᵐ ω ∂inputLaw ν, 0 ≤ initial ω) :
    TendstoInDistribution
      (fun n ω => Loynes.workload (fun k => f (ω (k : ℤ))) (initial ω) n) atTop
      (fun ω => Loynes.backwardWorkload (fun i => f (ω i)) 0)
      (fun _ => inputLaw ν) (inputLaw ν) := by
  exact Loynes.workload_tendstoInDistribution (fun (ω : ℤ → E) i => f (ω i)) initial
    (fun i => hf.comp (measurable_pi_apply i)) hInitial hNonneg
    (observable_stationary ν f hf)
    (observable_backward_drift ν f hf hInt hMean)
    (observable_forward_drift ν f hf hInt hMean)

end IID

end ButterflyQueues.QueueInput
