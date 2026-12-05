module
public import ButterflyQueues.ButterflyBlockTransport
public import ButterflyQueues.FifoPrefixAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.RealFifoBlockTransport
open Butterfly ButterflyDecomposition TailCoupling FifoLayerAccounting
variable {d s k : ℕ}

def routing (h : s + k ≤ d) (fixed : Component d s k) (marks : Fin d → Marks d) : Fin k → Marks k :=
  fun j v => marks (stage h j) (assemble fixed v)

def external (fixed : Component d s k) (arrivals : Inputs d) : Inputs k := fun v => arrivals (assemble fixed v)

def blockArrivals (h : s + k ≤ d) (marks : Fin d → Marks d) (arrivals : Inputs d) :
    (n : ℕ) → n ≤ k → Inputs d
  | 0, _ => arrivals
  | n + 1, hn => incoming (stage h ⟨n, by omega⟩) (blockArrivals h marks arrivals n (by omega))
      (marks (stage h ⟨n, by omega⟩))

/-- The proved graph isomorphism transports the actual real-time FIFO
merges and local-arrival-index routing used by population accounting. -/
theorem arrivals_transport (h : s + k ≤ d) (fixed : Component d s k)
    (marks : Fin d → Marks d) (arrivals : Inputs d) (n : ℕ) (hn : n ≤ k) (v : Address k) :
    blockArrivals h marks arrivals n hn (assemble fixed v) =
      FifoPrefixAccounting.arrivals (external fixed arrivals) (routing h fixed marks) n hn v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [blockArrivals, FifoPrefixAccounting.arrivals_succ]
    unfold incoming departures routed NatRoutingPoints.select
    rw [ButterflyBlockTransport.assemble_flip h fixed v ⟨n, by omega⟩]
    rw [ih (by omega) v, ih (by omega) (flipBit ⟨n, by omega⟩ v)]
    rfl

theorem block_eq_suffix (h : s + k ≤ d) (marks : Fin d → Marks d) (arrivals : Inputs d)
    (n : ℕ) (hn : n ≤ k) :
    blockArrivals h marks (FifoPrefixAccounting.arrivals arrivals marks s (by omega)) n hn =
      FifoPrefixAccounting.arrivals arrivals marks (s + n) (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockArrivals]
    change incoming (stage h ⟨n, by omega⟩)
      (blockArrivals h marks (FifoPrefixAccounting.arrivals arrivals marks s (by omega)) n (by omega))
      (marks (stage h ⟨n, by omega⟩)) = FifoPrefixAccounting.arrivals arrivals marks (s + n + 1) (by omega)
    rw [FifoPrefixAccounting.arrivals_succ, ih]
    rfl

theorem global_arrivals_transport (h : s + k ≤ d) (fixed : Component d s k)
    (marks : Fin d → Marks d) (arrivals : Inputs d) (n : ℕ) (hn : n ≤ k) (v : Address k) :
    FifoPrefixAccounting.arrivals arrivals marks (s + n) (by omega) (assemble fixed v) =
      FifoPrefixAccounting.arrivals
        (external fixed (FifoPrefixAccounting.arrivals arrivals marks s (by omega)))
        (routing h fixed marks) n hn v := by
  rw [← block_eq_suffix h marks arrivals n hn]
  exact arrivals_transport h fixed marks _ n hn v

theorem global_queue_population (h : s + k ≤ d) (fixed : Component d s k)
    (marks : Fin d → Marks d) (arrivals : Inputs d) (j : Fin k) (v : Address k) (port : Bool) (t : ℝ) :
    FifoPopulationAccounting.population
      (routed (FifoPrefixAccounting.arrivals arrivals marks (s + j.val) (by omega))
        (marks (stage h j)) (assemble fixed v) port) t =
      FifoPopulationAccounting.population
        (routed (FifoPrefixAccounting.arrivals
          (external fixed (FifoPrefixAccounting.arrivals arrivals marks s (by omega)))
          (routing h fixed marks) j.val j.isLt.le) ((routing h fixed marks) j) v port) t := by
  unfold routed NatRoutingPoints.select
  rw [global_arrivals_transport h fixed marks arrivals j.val j.isLt.le v]
  rfl
end ButterflyQueues.RealFifoBlockTransport
