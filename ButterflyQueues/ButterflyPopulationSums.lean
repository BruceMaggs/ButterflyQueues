module
public import ButterflyQueues.FifoPrefixAccounting
public import ButterflyQueues.ButterflyComponentLaws
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.ButterflyPopulationSums
open Butterfly ButterflyDecomposition TailCoupling

theorem prefix_sum {d : ℕ} (external : Inputs d) (marks : Fin d → Marks d)
    (t : ℝ) (n : ℕ) (hn : n ≤ d) :
    FifoPrefixAccounting.prefixPopulation external marks t n hn =
      ∑ s : Fin n, FifoLayerAccounting.population
        (FifoPrefixAccounting.arrivals external marks s.val (by omega))
          (marks ⟨s.val, by omega⟩) t := by
  induction n with
  | zero => simp [FifoPrefixAccounting.prefixPopulation]
  | succ n ih =>
    rw [FifoPrefixAccounting.prefixPopulation, ih (by omega), Fin.sum_univ_castSucc]
    rfl

theorem address_sum {d s k : ℕ} (h : s + k ≤ d) (f : Address d → ENNReal) :
    (∑ v : Address d, f v) =
      ∑ fixed : Component d s k, ∑ v : Address k, f (assemble fixed v) := by
  rw [← Equiv.sum_comp (addressEquiv h).symm f, Fintype.sum_prod_type]
  rfl

/-- The component roots partition both first-level output queues.
The vertical predecessor is reindexed by the actual bit-flip wiring. -/
theorem first_ports_sum {d s k : ℕ} (h : s + k ≤ d) (stage : Fin d)
    (f : Address d → Bool → ENNReal) :
    (∑ fixed : Component d s k, ∑ v : Address k,
      (f (assemble fixed v) false + f (flipBit stage (assemble fixed v)) true)) =
        ∑ v : Address d, (f v false + f v true) := by
  rw [← address_sum h (fun v => f v false + f (flipBit stage v) true),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm (flipBit stage) (flipBit_involutive stage))
    (fun v => f v true)
end ButterflyQueues.ButterflyPopulationSums
