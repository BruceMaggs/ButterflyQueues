module

public import Mathlib.Order.Fin.Basic

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Butterfly topology

A dimension-d butterfly has d + 1 vertex levels and d arc stages. A vertex
address is a d-bit word. Stage i either preserves the word (straight port,
false) or flips bit i (vertical port, true). Each output port denotes a
separate unit-capacity queue in the queueing model.
-/

public section

namespace ButterflyQueues
namespace Butterfly

/-- The address of a switch at a fixed level. -/
abbrev Address (dimension : ℕ) := Fin dimension → Bool

/-- The complete vertex set, including the terminal level. -/
abbrev Vertex (dimension : ℕ) := Fin (dimension + 1) × Address dimension

/-- Flip the bit used at a given butterfly stage. -/
def flipBit {dimension : ℕ} (stage : Fin dimension)
    (address : Address dimension) : Address dimension :=
  fun bit => if bit = stage then !address bit else address bit


@[simp] theorem flipBit_apply_self {dimension : ℕ} (stage : Fin dimension) (address : Address dimension) :
    flipBit stage address stage = !(address stage) := by
  simp [flipBit]

@[simp] theorem flipBit_apply_of_ne {dimension : ℕ} (stage bit : Fin dimension) (address : Address dimension)
    (h : bit ≠ stage) : flipBit stage address bit = address bit := by
  simp [flipBit, h]
/-- The switch reached by an output port at the given stage. -/
def nextAddress {dimension : ℕ} (stage : Fin dimension)
    (address : Address dimension) (port : Bool) : Address dimension :=
  if port then flipBit stage address else address

/-- Flipping a stage bit twice returns to the same address. -/
@[simp] theorem flipBit_involutive {dimension : ℕ} (stage : Fin dimension)
    (address : Address dimension) :
    flipBit stage (flipBit stage address) = address := by
  funext bit
  by_cases h : bit = stage <;> simp [flipBit, h]

/-- The straight arc preserves the address. -/
@[simp] theorem nextAddress_straight {dimension : ℕ} (stage : Fin dimension)
    (address : Address dimension) : nextAddress stage address false = address := by
  rfl

/-- The vertical arc flips exactly the stage bit. -/
@[simp] theorem nextAddress_vertical {dimension : ℕ} (stage : Fin dimension)
    (address : Address dimension) :
    nextAddress stage address true = flipBit stage address := by
  rfl

/-- Each port's address map is its own inverse. Thus the predecessors of x
are x on the straight port and flipBit stage x on the vertical port. -/
@[simp] theorem nextAddress_involutive {dimension : ℕ} (stage : Fin dimension)
    (address : Address dimension) (port : Bool) :
    nextAddress stage (nextAddress stage address port) port = address := by
  cases port <;> simp

/-- Each queue/arc is identified by its stage, source switch, and output port. -/
abbrev Arc (dimension : ℕ) := Fin dimension × Address dimension × Bool

/-- The source vertex of a butterfly arc. -/
def arcSource {dimension : ℕ} (arc : Arc dimension) : Vertex dimension :=
  (⟨arc.1.val, Nat.lt_succ_of_lt arc.1.isLt⟩, arc.2.1)

/-- The destination vertex is exactly one level later. -/
def arcTarget {dimension : ℕ} (arc : Arc dimension) : Vertex dimension :=
  (⟨arc.1.val + 1, Nat.succ_lt_succ arc.1.isLt⟩,
    nextAddress arc.1 arc.2.1 arc.2.2)

/-- Every arc advances one level; there are no backward dependencies. -/
theorem arcTarget_level {dimension : ℕ} (arc : Arc dimension) :
    (arcTarget arc).1.val = (arcSource arc).1.val + 1 := by
  rfl

end Butterfly
end ButterflyQueues
