module
public import ButterflyQueues.PopulationPathLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.FifoPopulationPath
open Butterfly TailCoupling FifoLayerAccounting
variable {d : ℕ}

theorem incoming_regular (stage : Fin d) (external : Inputs d) (marks : Marks d) (v : Address d) :
    Monotone (incoming stage external marks v) ∧ Tendsto (incoming stage external marks v) atTop atTop := by
  have hD (v : Address d) (port : Bool) : Monotone (departures external marks v port) := TailCoupling.departure_monotone _ 0
  exact ⟨mergeArrivals_monotone _ _ (hD v false) (hD (flipBit stage v) true),
    NatMergePoints.future (hD v false) (hD (flipBit stage v) true) (deadline_future _) (deadline_future _)⟩

theorem arrivals_regular (external : Inputs d) (marks : Fin d → Marks d)
    (hExternal : ∀ v, Monotone (external v) ∧ Tendsto (external v) atTop atTop)
    (n : ℕ) (hn : n ≤ d) (v : Address d) :
    Monotone (FifoPrefixAccounting.arrivals external marks n hn v) ∧
      Tendsto (FifoPrefixAccounting.arrivals external marks n hn v) atTop atTop := by
  cases n with
  | zero => exact hExternal v
  | succ n =>
    rw [FifoPrefixAccounting.arrivals_succ]
    exact incoming_regular _ _ _ v

theorem routed_regular (external : Inputs d) (marks : Marks d)
    (hExternal : ∀ v, Monotone (external v) ∧ Tendsto (external v) atTop atTop)
    (hInfinite : ∀ v port, {n : ℕ | marks v (n : ℤ) = port}.Infinite) (v : Address d) (port : Bool) :
    Monotone (routed external marks v port) ∧ Tendsto (routed external marks v port) atTop atTop := by
  exact ⟨(hExternal v).1.comp (Nat.nth_strictMono (hInfinite v port)).monotone,
    (hExternal v).2.comp (Nat.nth_strictMono (hInfinite v port)).tendsto_atTop⟩

def observation (path : ℝ → Fin d → Address d → Bool → ENNReal) (t : ℝ)
    (n : ℕ) (hn : n ≤ d) : ENNReal :=
  ∑ s : Fin n, ∑ v : Address d,
    (PopulationPathLaw.counts path t ⟨s.val, by omega⟩ v false +
      PopulationPathLaw.counts path t ⟨s.val, by omega⟩ v true)

theorem measurable_observation (t : ℝ) (n : ℕ) (hn : n ≤ d) :
    Measurable (fun path => observation path t n hn) := by
  have hEval (s : Fin d) (v : Address d) (port : Bool) :
      Measurable (fun path : ℝ → Fin d → Address d → Bool → ENNReal =>
        PopulationPathLaw.counts path t s v port) :=
    (measurable_pi_apply port).comp ((measurable_pi_apply v).comp
      ((measurable_pi_apply s).comp ((measurable_pi_apply t).comp
        PopulationPathLaw.measurable_counts)))
  unfold observation
  exact Finset.measurable_sum _ (fun s _ => Finset.measurable_sum _
    (fun v _ => (hEval ⟨s.val, by omega⟩ v false).add (hEval ⟨s.val, by omega⟩ v true)))
/-- Physical empty-start FIFO population of every prefix is exactly
the population observation of its existing real-time workload path. -/
theorem prefix_eq_observation (external : Inputs d) (marks : Fin d → Marks d)
    (hExternal : ∀ v, Monotone (external v) ∧ Tendsto (external v) atTop atTop)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ d) :
    FifoPrefixAccounting.prefixPopulation external marks t n hn =
      observation (LCFSBoundaryStateLaw.ordinary (fun _ => empty) (external, marks)) t n hn := by
  have hQueue (s : Fin d) (v : Address d) (port : Bool) :
      FifoPopulationAccounting.population
          (routed (FifoPrefixAccounting.arrivals external marks s.val s.isLt.le) (marks s) v port) t =
        PopulationPathLaw.counts
          (LCFSBoundaryStateLaw.ordinary (fun _ => empty) (external, marks)) t s v port := by
    have hRegular := routed_regular _ _ (arrivals_regular external marks hExternal s.val s.isLt.le)
      (hInfinite s) v port
    exact FifoPopulationAccounting.population_eq_ceil hRegular.1 hRegular.2 t ht
  induction n with
  | zero => simp [FifoPrefixAccounting.prefixPopulation, observation]
  | succ n ih =>
    rw [FifoPrefixAccounting.prefixPopulation, ih (by omega)]
    change _ = ∑ s : Fin (n + 1), _
    rw [Fin.sum_univ_castSucc]
    congr 1
    unfold FifoLayerAccounting.population
    apply Finset.sum_congr rfl
    intro v hv
    rw [hQueue ⟨n, by omega⟩ v false, hQueue ⟨n, by omega⟩ v true]
    rfl
end ButterflyQueues.FifoPopulationPath
