module
public import ButterflyQueues.ButterflyWindowLabels
public import Mathlib.Data.Fintype.BigOperators
import all ButterflyQueues.Butterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
namespace ButterflyQueues.ButterflyDecomposition
open ButterflyQueues.Butterfly

abbrev BlockVertex (d s k : ℕ) := {v : Vertex d // s ≤ v.1.val ∧ v.1.val ≤ s + k}
abbrev BlockArc (d s k : ℕ) := {a : Arc d // s ≤ a.1.val ∧ a.1.val < s + k}

def blockSource {d s k : ℕ} (arc : BlockArc d s k) : BlockVertex d s k :=
  ⟨arcSource arc.val, by
    change s ≤ arc.val.1.val ∧ arc.val.1.val ≤ s + k
    exact ⟨arc.property.1, arc.property.2.le⟩⟩

def blockTarget {d s k : ℕ} (arc : BlockArc d s k) : BlockVertex d s k :=
  ⟨arcTarget arc.val, by
    change s ≤ arc.val.1.val + 1 ∧ arc.val.1.val + 1 ≤ s + k
    have hb := arc.property
    omega⟩

def vertexEquiv {d s k : ℕ} (h : s + k ≤ d) : BlockVertex d s k ≃ Component d s k × Vertex k where
  toFun v := (outside v.val.2, (⟨v.val.1.val - s, by have hb := v.property; omega⟩, inside h v.val.2))
  invFun v := ⟨(⟨s + v.2.1.val, by have hv := v.2.1.isLt; omega⟩, assemble v.1 v.2.2), by
    change s ≤ s + v.2.1.val ∧ s + v.2.1.val ≤ s + k
    have hv := v.2.1.isLt
    omega⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have hb := v.property
      dsimp only
      omega
    · exact (addressEquiv h).left_inv v.val.2
  right_inv v := by
    apply Prod.ext
    · exact congrArg (fun p : Component d s k × Address k => p.1) ((addressEquiv h).right_inv (v.1, v.2.2))
    · apply Prod.ext
      · apply Fin.ext
        dsimp only
        omega
      · exact congrArg (fun p : Component d s k × Address k => p.2) ((addressEquiv h).right_inv (v.1, v.2.2))

def arcEquiv {d s k : ℕ} (h : s + k ≤ d) : BlockArc d s k ≃ Component d s k × Arc k where
  toFun a := (outside a.val.2.1, (⟨a.val.1.val - s, by have hb := a.property; omega⟩, inside h a.val.2.1, a.val.2.2))
  invFun a := ⟨(stage h a.2.1, assemble a.1 a.2.2.1, a.2.2.2), by
    change s ≤ s + a.2.1.val ∧ s + a.2.1.val < s + k
    have ha := a.2.1.isLt
    omega⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have hb := a.property
      dsimp only [stage]
      omega
    · apply Prod.ext
      · exact (addressEquiv h).left_inv a.val.2.1
      · rfl
  right_inv a := by
    apply Prod.ext
    · exact congrArg (fun p : Component d s k × Address k => p.1) ((addressEquiv h).right_inv (a.1, a.2.2.1))
    · apply Prod.ext
      · apply Fin.ext
        dsimp only [stage]
        omega
      · apply Prod.ext
        · exact congrArg (fun p : Component d s k × Address k => p.2) ((addressEquiv h).right_inv (a.1, a.2.2.1))
        · rfl

/-- Isomorphism of directed, port-labelled graphs: the actual consecutive
stage subgraph is a disjoint union of complete smaller butterflies. -/
structure Decomposition (d s k : ℕ) where
  vertices : BlockVertex d s k ≃ Component d s k × Vertex k
  arcs : BlockArc d s k ≃ Component d s k × Arc k
  source : ∀ a, vertices (blockSource a) = ((arcs a).1, arcSource (arcs a).2)
  target : ∀ a, vertices (blockTarget a) = ((arcs a).1, arcTarget (arcs a).2)
  port : ∀ a, (arcs a).2.2.2 = a.val.2.2

/-- Every block of k consecutive stages in a d-dimensional butterfly is
isomorphic to disjoint k-dimensional butterflies indexed by the fixed bits. -/
def decomposition {d s k : ℕ} (h : s + k ≤ d) : Decomposition d s k where
  vertices := vertexEquiv h
  arcs := arcEquiv h
  source a := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Fin.ext; rfl
      · rfl
  target a := by
    let j : Fin k := ⟨a.val.1.val - s, by have hb := a.property; omega⟩
    have hj : stage h j = a.val.1 := by
      apply Fin.ext
      have hb := a.property
      dsimp only [stage, j]
      omega
    have hs := split_next h j a.val.2.1 a.val.2.2
    rw [hj] at hs
    apply Prod.ext
    · exact congrArg (fun p : Component d s k × Address k => p.1) hs
    · apply Prod.ext
      · apply Fin.ext
        have hb := a.property
        change a.val.1.val + 1 - s = (a.val.1.val - s) + 1
        omega
      · exact congrArg (fun p : Component d s k × Address k => p.2) hs
  port a := rfl

theorem outside_card {d s k : ℕ} (h : s + k ≤ d) : Fintype.card (Outside d s k) = d - k := by
  classical
  change Fintype.card {bit : Fin d // ¬Active s k bit} = d - k
  rw [Fintype.card_subtype_compl, ← Fintype.card_congr (activeEquiv h)]
  simp only [Fintype.card_fin]

/-- There are exactly 2^(d-k) disjoint copies in the decomposition. -/
theorem component_card {d s k : ℕ} (h : s + k ≤ d) : Fintype.card (Component d s k) = 2 ^ (d - k) := by
  classical
  change Fintype.card (Outside d s k → Bool) = _
  rw [Fintype.card_fun, outside_card h]
  rfl

def componentOf {d s k : ℕ} (h : s + k ≤ d) (v : BlockVertex d s k) : Component d s k :=
  ((decomposition h).vertices v).1

theorem edge_stays_in_component {d s k : ℕ} (h : s + k ≤ d) (a : BlockArc d s k) :
    componentOf h (blockSource a) = componentOf h (blockTarget a) := by
  unfold componentOf
  rw [(decomposition h).source a, (decomposition h).target a]

theorem no_edges_between_components {d s k : ℕ} (h : s + k ≤ d)
    (c₁ c₂ : Component d s k) (hne : c₁ ≠ c₂) (a : BlockArc d s k) :
    ¬(componentOf h (blockSource a) = c₁ ∧ componentOf h (blockTarget a) = c₂) := by
  rintro ⟨hs, ht⟩
  apply hne
  have he := edge_stays_in_component h a
  rwa [hs, ht] at he

/-- The tail after the first stage consists of copies of the
(d-1)-dimensional butterfly, with the same straight/vertical port labels. -/
def afterFirstDecomposition (d : ℕ) (hd : 0 < d) : Decomposition d 1 (d - 1) :=
  decomposition (by omega)

theorem after_first_has_two_components (d : ℕ) (hd : 0 < d) :
    Fintype.card (Component d 1 (d - 1)) = 2 := by
  rw [component_card (show 1 + (d - 1) ≤ d by omega), show d - (d - 1) = 1 by omega]
  rfl
end ButterflyQueues.ButterflyDecomposition
