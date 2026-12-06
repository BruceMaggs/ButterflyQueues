module
public import ButterflyQueues.Butterfly
public import Mathlib.Data.Fintype.Card
set_option linter.style.header false
@[expose] public section

namespace ButterflyQueues.Hypercube
open Butterfly

abbrev Node (d : ℕ) := Address d

/-- Directed outgoing edges are indexed by their source and changed bit.
The opposite direction is a distinct queue with a distinct server. -/
abbrev Edge (d : ℕ) := Node d × Fin d

def target {d : ℕ} (edge : Edge d) : Node d := flipBit edge.2 edge.1

theorem target_ne_source {d : ℕ} (edge : Edge d) : target edge ≠ edge.1 := by
  intro h
  have he := congrFun h edge.2
  have he' : (!(edge.1 edge.2)) = edge.1 edge.2 := by
    simpa only [target, flipBit_apply_self] using he
  cases hb : edge.1 edge.2 <;> simp [hb] at he'

theorem outgoing_targets_injective {d : ℕ} (node : Node d) :
    Function.Injective (fun bit : Fin d => target (node, bit)) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp only [target, flipBit_apply_self, flipBit_apply_of_ne j i node hij] at he
  cases hb : node i <;> simp [hb] at he

/-- Exactly one physical directed edge corresponds to each diagonal queue.
Straight butterfly arcs are local transfers and have no physical edge. -/
def diagonalEquiv (d : ℕ) : (Fin d × Address d) ≃ Edge d where
  toFun pair := (pair.2, pair.1)
  invFun edge := (edge.2, edge.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem diagonal_target {d : ℕ} (stage : Fin d) (node : Node d) :
    target (diagonalEquiv d (stage, node)) = nextAddress stage node true := by
  simp only [diagonalEquiv, Equiv.coe_fn_mk, target, nextAddress_vertical]

@[simp] theorem straight_is_local {d : ℕ} (stage : Fin d) (node : Node d) :
    nextAddress stage node false = node := nextAddress_straight stage node

theorem outgoing_count (d : ℕ) : Fintype.card (Fin d) = d := Fintype.card_fin d

end ButterflyQueues.Hypercube
