module
public import ButterflyQueues.FifoNetwork
public import Mathlib.Data.Fintype.Card
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace ButterflyQueues.ButterflyDecomposition
open ButterflyQueues.Butterfly

/-- The bits changed in a block of k stages starting at s. -/
abbrev Active (s k : ℕ) {d : ℕ} (bit : Fin d) : Prop := s ≤ bit.val ∧ bit.val < s + k
abbrev Outside (d s k : ℕ) := {bit : Fin d // ¬Active s k bit}
abbrev Component (d s k : ℕ) := Outside d s k → Bool

def stage {d s k : ℕ} (h : s + k ≤ d) (j : Fin k) : Fin d := ⟨s + j.val, by omega⟩

def activeEquiv {d s k : ℕ} (h : s + k ≤ d) : Fin k ≃ {bit : Fin d // Active s k bit} where
  toFun j := ⟨stage h j, by change s ≤ s + j.val ∧ s + j.val < s + k; omega⟩
  invFun bit := ⟨bit.val.val - s, by have hb := bit.property; unfold Active at hb; omega⟩
  left_inv j := by apply Fin.ext; dsimp [stage]; omega
  right_inv bit := by apply Subtype.ext; apply Fin.ext; have hb := bit.property; unfold Active at hb; dsimp [stage]; omega

def inside {d s k : ℕ} (h : s + k ≤ d) (address : Address d) : Address k := fun j => address (stage h j)
def outside {d s k : ℕ} (address : Address d) : Component d s k := fun bit => address bit.val

def assemble {d s k : ℕ} (fixed : Component d s k) (inner : Address k) : Address d := fun bit =>
  if hb : Active s k bit then inner ⟨bit.val - s, by unfold Active at hb; omega⟩ else fixed ⟨bit, hb⟩

theorem assemble_stage {d s k : ℕ} (h : s + k ≤ d) (fixed : Component d s k) (inner : Address k) (j : Fin k) :
    assemble fixed inner (stage h j) = inner j := by
  have ha : Active s k (stage h j) := by change s ≤ s + j.val ∧ s + j.val < s + k; omega
  rw [assemble, dite_eq_left ha]
  congr 1
  apply Fin.ext
  dsimp [stage]
  omega

theorem assemble_outside {d s k : ℕ} (fixed : Component d s k) (inner : Address k) (bit : Outside d s k) :
    assemble fixed inner bit.val = fixed bit := by rw [assemble, dite_eq_right bit.property]

def addressEquiv {d s k : ℕ} (h : s + k ≤ d) : Address d ≃ Component d s k × Address k where
  toFun address := (outside address, inside h address)
  invFun parts := assemble parts.1 parts.2
  left_inv address := by
    funext bit
    unfold assemble
    dsimp only
    split_ifs with hb
    · change address (stage h ⟨bit.val - s, by unfold Active at hb; omega⟩) = address bit
      congr 1
      apply Fin.ext
      have hs := hb.1
      dsimp [stage]
      omega
    · rfl
  right_inv parts := by
    apply Prod.ext
    · funext bit
      exact assemble_outside parts.1 parts.2 bit
    · funext j
      exact assemble_stage h parts.1 parts.2 j

theorem stage_injective {d s k : ℕ} (h : s + k ≤ d) : Function.Injective (stage h) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  dsimp [stage] at hv
  omega

/-- An internal bit flip changes only the smaller butterfly's label. -/
theorem split_flip {d s k : ℕ} (h : s + k ≤ d) (j : Fin k) (address : Address d) :
    addressEquiv h (flipBit (stage h j) address) =
      ((addressEquiv h address).1, flipBit j ((addressEquiv h address).2)) := by
  apply Prod.ext
  · funext bit
    change flipBit (stage h j) address bit.val = address bit.val
    apply flipBit_apply_of_ne
    intro he
    apply bit.property
    rw [he]
    change s ≤ s + j.val ∧ s + j.val < s + k
    omega
  · funext bit
    change flipBit (stage h j) address (stage h bit) = flipBit j (inside h address) bit
    by_cases he : bit = j
    · subst bit
      rw [flipBit_apply_self, flipBit_apply_self]
      rfl
    · rw [flipBit_apply_of_ne _ _ _ (fun heq => he (stage_injective h heq)), flipBit_apply_of_ne _ _ _ he]
      rfl

theorem split_next {d s k : ℕ} (h : s + k ≤ d) (j : Fin k) (address : Address d) (port : Bool) :
    addressEquiv h (nextAddress (stage h j) address port) =
      ((addressEquiv h address).1, nextAddress j ((addressEquiv h address).2) port) := by
  cases port with
  | false => simp only [nextAddress_straight]
  | true => simpa only [nextAddress_vertical] using split_flip h j address
end ButterflyQueues.ButterflyDecomposition
