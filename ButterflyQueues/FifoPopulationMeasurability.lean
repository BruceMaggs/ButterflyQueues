module
public import ButterflyQueues.FifoPrefixAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.FifoPopulationMeasurability
open Butterfly TailCoupling
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

theorem queue (arrival : Ω → ℕ → ℝ) (hArrival : ∀ n, Measurable (fun ω => arrival ω n)) (t : ℝ) :
    Measurable (fun ω => FifoPopulationAccounting.population (arrival ω) t) := by
  unfold FifoPopulationAccounting.population
  exact Measurable.tsum (fun n => Measurable.ite
    ((measurableSet_le (hArrival n) measurable_const).inter
      (measurableSet_lt measurable_const (FifoInitialState.measurable_departure arrival (fun _ => 0)
        hArrival measurable_const n))) measurable_const measurable_const)

theorem arrivals (n : ℕ) (hn : n ≤ d) : Measurable
    (fun pair : Inputs d × (Fin d → Marks d) => FifoPrefixAccounting.arrivals pair.1 pair.2 n hn) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h := (AdaptiveNetworkRouting.measurable_singleStep ⟨n, by omega⟩ FifoLayerAccounting.empty).comp
      ((ih (by omega)).prodMk ((measurable_pi_apply (⟨n, by omega⟩ : Fin d)).comp measurable_snd))
    simpa only [FifoPrefixAccounting.arrivals_succ, FifoLayerAccounting.incoming_eq_singleStep, Function.comp_def] using h

theorem layer (t : ℝ) : Measurable
    (fun pair : Inputs d × Marks d => FifoLayerAccounting.population pair.1 pair.2 t) := by
  have hQueue (v : Address d) (port : Bool) : Measurable
      (fun pair : Inputs d × Marks d => FifoPopulationAccounting.population
        (FifoLayerAccounting.routed pair.1 pair.2 v port) t) := by
    apply queue _ _ t
    intro n
    exact measurable_select _ _
      (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst))
      (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) port n
  unfold FifoLayerAccounting.population
  exact Finset.measurable_sum _ (fun v _ => (hQueue v false).add (hQueue v true))

theorem prefix_population (t : ℝ) (n : ℕ) (hn : n ≤ d) : Measurable
    (fun pair : Inputs d × (Fin d → Marks d) => FifoPrefixAccounting.prefixPopulation pair.1 pair.2 t n hn) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih (by omega)).add ((layer t).comp ((arrivals n (by omega)).prodMk
      ((measurable_pi_apply (⟨n, by omega⟩ : Fin d)).comp measurable_snd)))
end ButterflyQueues.FifoPopulationMeasurability
