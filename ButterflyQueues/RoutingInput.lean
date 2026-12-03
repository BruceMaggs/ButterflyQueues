module
public import ButterflyQueues.PoissonInput
public import ButterflyQueues.RoutingRate

set_option linter.style.header false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace ButterflyQueues.QueueInput

theorem routing_count_eq_work (routing : ℕ → Bool) (port : Bool) (n : ℕ) :
    (Nat.count (fun i => routing i = port) n : ℝ) =
      Loynes.forwardSum (fun i => routedWork port (routing i)) n := by
  induction n with
  | zero => simp [Loynes.forwardSum]
  | succ n ih =>
      rw [Nat.count_succ]
      simp only [Loynes.forwardSum, Finset.sum_range_succ] at ih ⊢
      rw [Nat.cast_add, ih]
      by_cases h : routing n = port <;> simp [routedWork, h]

theorem routingMark_average (p : unitInterval) (port : Bool) :
    ∀ᵐ routing ∂inputLaw (bernoulliMeasure true false p),
      Tendsto (fun n => (Nat.count (fun i => routing (i : ℤ) = port) n : ℝ) / (n : ℝ))
        atTop (𝓝 (portProbability p port)) := by
  have h := observable_average (bernoulliMeasure true false p) (routedWork port)
    (measurable_of_countable _) (integrable_bernoulliMeasure true false p _)
    (fun n : ℕ => (n : ℤ)) (by exact_mod_cast Int.ofNat_injective)
  rw [integral_routedWork p port] at h
  simpa only [routing_count_eq_work] using h

/-- Independent local routing-mark sequences for all switches. This is
separate from the external source space, so their product makes external
arrivals independent of all routing decisions. -/
noncomputable def routingInputLaw (ι : Type*) (p : unitInterval) : Measure (ι → ℤ → Bool) :=
  Measure.infinitePi (fun _ : ι => inputLaw (bernoulliMeasure true false p))

instance routingInputLaw_probability (ι : Type*) (p : unitInterval) :
    IsProbabilityMeasure (routingInputLaw ι p) := by
  unfold routingInputLaw
  infer_instance

theorem independent_routingMarks (ι : Type*) (p : unitInterval) :
    iIndepFun (fun i : ι => fun ω : ι → ℤ → Bool => ω i) (routingInputLaw ι p) :=
  iIndepFun_infinitePi (fun _ => measurable_id)

theorem all_routing_frequencies (ι : Type*) [Countable ι] (p : unitInterval) :
    ∀ᵐ ω ∂routingInputLaw ι p, ∀ i : ι, ∀ port : Bool,
      Tendsto (fun n => (Nat.count (fun k => ω i (k : ℤ) = port) n : ℝ) / (n : ℝ))
        atTop (𝓝 (portProbability p port)) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro port
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => inputLaw (bernoulliMeasure true false p)) i).quasiMeasurePreserving.ae
    (routingMark_average p port)

end ButterflyQueues.QueueInput
