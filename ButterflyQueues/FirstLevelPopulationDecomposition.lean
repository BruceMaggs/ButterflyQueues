module
public import ButterflyQueues.ButterflyPopulationSums
public import ButterflyQueues.RealFifoBlockTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.FirstLevelPopulationDecomposition
open Butterfly ButterflyDecomposition TailCoupling ButterflyPopulationSums
variable {k : ℕ}

def root (fixed : Component (k + 1) 1 k) (external : Inputs (k + 1))
    (marks : Fin (k + 1) → Marks (k + 1)) (t : ℝ) : ENNReal :=
  ∑ v : Address k,
    (FifoPopulationAccounting.population (FifoLayerAccounting.routed external (marks 0) (assemble fixed v) false) t +
      FifoPopulationAccounting.population (FifoLayerAccounting.routed external (marks 0)
        (flipBit 0 (assemble fixed v)) true) t)

def localExternal (fixed : Component (k + 1) 1 k) (external : Inputs (k + 1))
    (marks : Fin (k + 1) → Marks (k + 1)) : Inputs k :=
  RealFifoBlockTransport.external fixed (FifoPrefixAccounting.arrivals external marks 1 (by omega))

def localMarks (fixed : Component (k + 1) 1 k)
    (marks : Fin (k + 1) → Marks (k + 1)) : Fin k → Marks k :=
  RealFifoBlockTransport.routing (show 1 + k ≤ k + 1 by omega) fixed marks

theorem root_sum (external : Inputs (k + 1)) (marks : Fin (k + 1) → Marks (k + 1)) (t : ℝ) :
    (∑ fixed : Component (k + 1) 1 k, root fixed external marks t) =
      FifoLayerAccounting.population external (marks 0) t :=
  first_ports_sum (show 1 + k ≤ k + 1 by omega) 0
    (fun v port => FifoPopulationAccounting.population (FifoLayerAccounting.routed external (marks 0) v port) t)

theorem local_queue (fixed : Component (k + 1) 1 k)
    (external : Inputs (k + 1)) (marks : Fin (k + 1) → Marks (k + 1))
    (j : Fin k) (v : Address k) (port : Bool) (t : ℝ) :
    FifoPopulationAccounting.population (FifoLayerAccounting.routed
      (FifoPrefixAccounting.arrivals external marks j.succ.val (by omega))
        (marks j.succ) (assemble fixed v) port) t =
      FifoPopulationAccounting.population (FifoLayerAccounting.routed
        (FifoPrefixAccounting.arrivals (localExternal fixed external marks) (localMarks fixed marks) j.val j.isLt.le)
          (localMarks fixed marks j) v port) t := by
  have hStage : stage (show 1 + k ≤ k + 1 by omega) j = j.succ := by
    apply Fin.ext
    simp only [stage, Fin.val_succ]
    omega
  have hQ := RealFifoBlockTransport.global_queue_population (show 1 + k ≤ k + 1 by omega)
    fixed marks external j v port t
  rw [hStage] at hQ
  have hA : FifoPrefixAccounting.arrivals external marks (1 + j.val) (by omega) =
      FifoPrefixAccounting.arrivals external marks (j.val + 1) (by omega) := by congr 1 <;> omega
  rw [hA] at hQ
  exact hQ

theorem layer_sum (external : Inputs (k + 1)) (marks : Fin (k + 1) → Marks (k + 1)) (j : Fin k) (t : ℝ) :
    (∑ fixed : Component (k + 1) 1 k,
      FifoLayerAccounting.population
        (FifoPrefixAccounting.arrivals (localExternal fixed external marks) (localMarks fixed marks) j.val j.isLt.le)
          (localMarks fixed marks j) t) =
      FifoLayerAccounting.population (FifoPrefixAccounting.arrivals external marks j.succ.val (by omega))
        (marks j.succ) t := by
  unfold FifoLayerAccounting.population
  rw [address_sum (show 1 + k ≤ k + 1 by omega)
    (fun v => FifoPopulationAccounting.population
      (FifoLayerAccounting.routed (FifoPrefixAccounting.arrivals external marks j.succ.val (by omega))
        (marks j.succ) v false) t + FifoPopulationAccounting.population
          (FifoLayerAccounting.routed (FifoPrefixAccounting.arrivals external marks j.succ.val (by omega))
            (marks j.succ) v true) t)]
  apply Finset.sum_congr rfl
  intro fixed hf
  apply Finset.sum_congr rfl
  intro v hv
  rw [local_queue fixed external marks j v false, local_queue fixed external marks j v true]

/-- The physical population of a whole prefix decomposes into its
first queues and the actual smaller butterfly components. -/
theorem prefix_decomposition (external : Inputs (k + 1)) (marks : Fin (k + 1) → Marks (k + 1))
    (t : ℝ) (n : ℕ) (hn : n ≤ k) :
    FifoPrefixAccounting.prefixPopulation external marks t (n + 1) (by omega) =
      ∑ fixed : Component (k + 1) 1 k,
        (root fixed external marks t + FifoPrefixAccounting.prefixPopulation
          (localExternal fixed external marks) (localMarks fixed marks) t n hn) := by
  rw [prefix_sum, Fin.sum_univ_succ, Finset.sum_add_distrib, root_sum]
  congr 1
  simp_rw [prefix_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact (layer_sum external marks ⟨j.val, by omega⟩ t).symm
end ButterflyQueues.FirstLevelPopulationDecomposition
