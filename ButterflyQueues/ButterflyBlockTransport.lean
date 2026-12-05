module
public import ButterflyQueues.ButterflyDecomposition
import all ButterflyQueues.FifoNetwork
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
noncomputable section
namespace ButterflyQueues.ButterflyBlockTransport
open ButterflyQueues.Butterfly ButterflyQueues.ButterflyDecomposition

theorem assemble_flip {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k)
    (inner : Address k) (j : Fin k) :
    flipBit (stage h j) (assemble fixed inner) = assemble fixed (flipBit j inner) := by
  apply (addressEquiv h).injective
  change addressEquiv h (flipBit (stage h j) ((addressEquiv h).symm (fixed, inner))) =
    addressEquiv h ((addressEquiv h).symm (fixed, flipBit j inner))
  rw [split_flip, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def restrictedRouting {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k)
    (routing : Routing d) : Routing k := fun j address => routing (stage h j) (assemble fixed address)

def restrictedExternal {d s k : ℕ} (fixed : Component d s k) (external : ExternalArrivals d) :
    ExternalArrivals k := fun address => external (assemble fixed address)

/-- Actual FIFO recursion on the selected consecutive-stage block, with
incoming streams at the block boundary supplied as its external streams. -/
def blockArrivals {d s k : ℕ} (h : s + k ≤ d) (routing : Routing d) (external : ExternalArrivals d) :
    (level : ℕ) → level ≤ k → Address d → ℕ → ArrivalTime
  | 0, _, address => external address
  | level + 1, hLevel, address =>
      let j : Fin k := ⟨level, by omega⟩
      let previous := blockArrivals h routing external level (by omega)
      let other := flipBit (stage h j) address
      mergeArrivals
        (fifoSwitchDepartures (routing (stage h j) address) (previous address) false)
        (fifoSwitchDepartures (routing (stage h j) other) (previous other) true)

/-- The labelled graph decomposition transports the actual routing,
merging and FIFO dynamics, including ties and missing arrivals. -/
theorem arrivals_transport {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k)
    (routing : Routing d) (external : ExternalArrivals d) :
    ∀ (level : ℕ) (hLevel : level ≤ k) (address : Address k),
      blockArrivals h routing external level hLevel (assemble fixed address) =
        fifoArrivals k (restrictedRouting h fixed routing) (restrictedExternal fixed external) level hLevel address := by
  intro level
  induction level with
  | zero => intro hLevel address; rfl
  | succ level ih =>
    intro hLevel address
    rw [blockArrivals, fifoArrivals]
    dsimp only
    rw [assemble_flip h fixed address ⟨level, by omega⟩]
    rw [ih (by omega) address, ih (by omega) (flipBit ⟨level, by omega⟩ address)]
    rfl

/-- A block entered by the original FIFO network has exactly the
original network's suffix dynamics, with its actual boundary arrivals. -/
theorem block_eq_suffix {d s k : ℕ} (h : s + k ≤ d) (routing : Routing d)
    (external : ExternalArrivals d) :
    ∀ (level : ℕ) (hLevel : level ≤ k) (address : Address d),
      blockArrivals h routing (fifoArrivals d routing external s (by omega)) level hLevel address =
        fifoArrivals d routing external (s + level) (by omega) address := by
  intro level
  induction level with
  | zero => intro hLevel address; rfl
  | succ level ih =>
    intro hLevel address
    rw [blockArrivals]
    simp only [Nat.add_succ]
    rw [fifoArrivals]
    dsimp only
    rw [ih (by omega) address, ih (by omega) (flipBit (stage h ⟨level, by omega⟩) address)]
    rfl

/-- Restricting an actual FIFO network to a component of a stage block
produces exactly the smaller butterfly fed by its actual boundary streams. -/
theorem global_arrivals_transport {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k)
    (routing : Routing d) (external : ExternalArrivals d) (level : ℕ) (hLevel : level ≤ k) (address : Address k) :
    fifoArrivals d routing external (s + level) (by omega) (assemble fixed address) =
      fifoArrivals k (restrictedRouting h fixed routing)
        (restrictedExternal fixed (fifoArrivals d routing external s (by omega))) level hLevel address := by
  rw [← block_eq_suffix h routing external level hLevel (assemble fixed address)]
  exact arrivals_transport h fixed routing _ level hLevel address

def embedArc {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k) (arc : Arc k) : Arc d :=
  (stage h arc.1, assemble fixed arc.2.1, arc.2.2)

theorem global_departures_transport {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k)
    (routing : Routing d) (external : ExternalArrivals d) (arc : Arc k) :
    fifoDepartures routing external (embedArc h fixed arc) =
      fifoDepartures (restrictedRouting h fixed routing)
        (restrictedExternal fixed (fifoArrivals d routing external s (by omega))) arc := by
  rw [fifoDepartures, fifoDepartures]
  change fifoSwitchDepartures (routing (stage h arc.1) (assemble fixed arc.2.1))
    (fifoArrivals d routing external (s + arc.1.val) (by omega) (assemble fixed arc.2.1)) arc.2.2 = _
  rw [global_arrivals_transport h fixed routing external arc.1.val (by omega) arc.2.1]
  rfl
end ButterflyQueues.ButterflyBlockTransport
