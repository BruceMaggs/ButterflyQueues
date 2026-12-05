module
public import ButterflyQueues.RealIntervalRing
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Union

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.FiniteRealGrid
open SourceIntervalUnions

/-- A finite ordered endpoint list, continued constantly after its last endpoint. -/
def grid (E : Finset ℝ) (hE : E.Nonempty) (n : ℕ) : ℝ :=
  E.orderEmbOfFin rfl ⟨min n (E.card - 1), by have := Finset.card_pos.mpr hE; omega⟩

theorem grid_monotone (E : Finset ℝ) (hE : E.Nonempty) : Monotone (grid E hE) := by
  intro m n hmn
  apply (E.orderEmbOfFin rfl).monotone
  exact min_le_min_right _ hmn

theorem grid_strict {E : Finset ℝ} (hE : E.Nonempty) {i j : ℕ} (hij : i < j) (hj : j < E.card) :
    grid E hE i < grid E hE j := by
  apply (E.orderEmbOfFin rfl).strictMono
  change min i (E.card - 1) < min j (E.card - 1)
  omega

def rank (E : Finset ℝ) (x : ℝ) (hx : x ∈ E) : ℕ :=
  ((E.orderIsoOfFin rfl).symm ⟨x, hx⟩).val

theorem rank_lt (E : Finset ℝ) (x : ℝ) (hx : x ∈ E) : rank E x hx < E.card :=
  ((E.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt

theorem grid_rank (E : Finset ℝ) (hE : E.Nonempty) (x : ℝ) (hx : x ∈ E) :
    grid E hE (rank E x hx) = x := by
  have hRank := rank_lt E x hx
  have hMin : min (rank E x hx) (E.card - 1) = rank E x hx := min_eq_left (by omega)
  simp only [grid, hMin]
  exact congrArg Subtype.val ((E.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

/-- Any interval between two grid endpoints is exactly a finite union
of consecutive cells, including the reversed or coincident endpoint cases. -/
theorem interval_region {g : ℕ → ℝ} (hg : Monotone g) (a b : ℕ) :
    Ioc (g a) (g b) = region g (Finset.Ico a b) := by
  ext x
  constructor
  · intro hx
    have hab : a ≤ b := by
      by_contra h
      exact (not_lt_of_ge ((hx.2.trans (hg (Nat.le_of_lt (Nat.lt_of_not_ge h)))))) hx.1
    have hx' : x ∈ Ioc ((fun i => g (a + i)) 0) ((fun i => g (a + i)) (b - a)) := by
      simpa only [Nat.add_zero, Nat.add_sub_of_le hab] using hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (b - a) (fun i => g (a + i)) hx')
    apply mem_iUnion₂.mpr
    refine ⟨a + i, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, ?_⟩
    simpa only [cell, Nat.add_assoc] using hxi
  · intro hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    have hi' := Finset.mem_Ico.mp hi
    exact ⟨(hg hi'.1).trans_lt hxi.1, hxi.2.trans (hg (by omega))⟩


/-- A finite family of finite interval unions admits one common grid.
Every selected cell is nonempty, so disjoint regions have disjoint indices. -/
theorem common_grid {J : Type*} [Fintype J] (pieces : J → Finset (ℝ × ℝ)) :
    ∃ g : ℕ → ℝ, Monotone g ∧ ∃ G : J → Finset ℕ,
      (∀ j, region g (G j) = ⋃ ab ∈ pieces j, Ioc ab.1 ab.2) ∧
      (∀ j i, i ∈ G j → (cell g i).Nonempty) := by
  classical
  let P := Finset.univ.biUnion pieces
  let E : Finset ℝ := insert 0 ((P.image Prod.fst) ∪ (P.image Prod.snd))
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  let r (x : ℝ) : ℕ := if hx : x ∈ E then rank E x hx else 0
  have hEnds (j : J) (ab : ℝ × ℝ) (hab : ab ∈ pieces j) : ab.1 ∈ E ∧ ab.2 ∈ E := by
    have hP : ab ∈ P := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hab⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab, hP, rfl⟩)),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab, hP, rfl⟩))⟩
  have hValue (x : ℝ) (hx : x ∈ E) : grid E hE (r x) = x := by
    dsimp [r]
    rw [dite_eq_left hx, grid_rank]
  have hRank (x : ℝ) (hx : x ∈ E) : r x < E.card := by
    dsimp [r]
    rw [dite_eq_left hx]
    exact rank_lt E x hx
  let G (j : J) : Finset ℕ := (pieces j).biUnion (fun ab => Finset.Ico (r ab.1) (r ab.2))
  refine ⟨grid E hE, grid_monotone E hE, G, ?_, ?_⟩
  · intro j
    have hInterval (ab : ℝ × ℝ) (hab : ab ∈ pieces j) :
        Ioc ab.1 ab.2 = region (grid E hE) (Finset.Ico (r ab.1) (r ab.2)) := by
      calc
        Ioc ab.1 ab.2 = Ioc (grid E hE (r ab.1)) (grid E hE (r ab.2)) := by
          rw [hValue ab.1 (hEnds j ab hab).1, hValue ab.2 (hEnds j ab hab).2]
        _ = _ := interval_region (grid_monotone E hE) _ _
    ext x
    simp only [region, G, mem_iUnion, Finset.mem_biUnion, exists_prop]
    constructor
    · rintro ⟨i, ⟨ab, hab, hi⟩, hx⟩
      exact ⟨ab, hab, (hInterval ab hab).symm ▸ mem_iUnion₂.mpr ⟨i, hi, hx⟩⟩
    · rintro ⟨ab, hab, hx⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hInterval ab hab ▸ hx)
      exact ⟨i, ⟨ab, hab, hi⟩, hxi⟩
  · intro j i hi
    obtain ⟨ab, hab, hiab⟩ := Finset.mem_biUnion.mp hi
    have hiBound := (Finset.mem_Ico.mp hiab).2
    have hEndRank := hRank ab.2 (hEnds j ab hab).2
    exact nonempty_Ioc.mpr (grid_strict hE (Nat.lt_succ_self i) (by omega))

/-- Disjoint sets represented on a grid by nonempty cells necessarily
use disjoint cell-index groups. -/
theorem groups_disjoint {J : Type*} {g : ℕ → ℝ} {G : J → Finset ℕ}
    (hCells : ∀ j i, i ∈ G j → (cell g i).Nonempty)
    (hRegions : Pairwise (fun j k => Disjoint (region g (G j)) (region g (G k)))) :
    Pairwise (fun j k => Disjoint (G j) (G k)) := by
  intro j k hjk
  apply Finset.disjoint_left.mpr
  intro i hij hik
  obtain ⟨x, hx⟩ := hCells j i hij
  exact Set.disjoint_left.mp (hRegions hjk)
    (mem_iUnion₂.mpr ⟨i, hij, hx⟩) (mem_iUnion₂.mpr ⟨i, hik, hx⟩)

/-- Members of the interval ring have an explicit finite interval-union
representation. Endpoints are kept as pairs to permit common refinements. -/
theorem finite_union_of_mem {s : Set ℝ} (hs : s ∈ RealIntervalRing.ring) :
    ∃ P : Finset (ℝ × ℝ), s = ⋃ ab ∈ P, Ioc ab.1 ab.2 := by
  classical
  obtain ⟨F, hF, hSub, hSup⟩ := hs
  have hIntervals (t : F) : ∃ a b : ℝ, a ≤ b ∧ (t : Set ℝ) = Ioc a b := hSub t.property
  choose a b hab hEq using hIntervals
  refine ⟨F.attach.image (fun t => (a t, b t)), ?_⟩
  rw [← hSup, Finset.sup'_eq_sup, Finset.sup_set_eq_biUnion]
  ext x
  simp only [id_eq, mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨(a ⟨t, ht⟩, b ⟨t, ht⟩), ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, hEq ⟨t, ht⟩ ▸ hx⟩
  · rintro ⟨_, ⟨t, _, rfl⟩, hx⟩
    exact ⟨t, t.property, (hEq t).symm ▸ hx⟩

/-- Any finite family of interval-ring sets has a common grid representation. -/
theorem ring_common_grid {J : Type*} [Fintype J] (sets : J → Set ℝ)
    (hSets : ∀ j, sets j ∈ RealIntervalRing.ring) :
    ∃ g : ℕ → ℝ, Monotone g ∧ ∃ G : J → Finset ℕ,
      (∀ j, region g (G j) = sets j) ∧
      (∀ j i, i ∈ G j → (cell g i).Nonempty) := by
  choose pieces hPieces using (fun j => finite_union_of_mem (hSets j))
  obtain ⟨g, hg, G, hG, hCells⟩ := common_grid pieces
  exact ⟨g, hg, G, fun j => (hG j).trans (hPieces j).symm, hCells⟩

/-- The actual source satisfies the full joint Poisson count law on all
disjoint interval-ring regions; no common grid is part of the assumptions. -/
theorem ring_joint_count_law {rate : ℝ≥0} (hr : 0 < rate) (k : ℕ) (sets : Fin k → Set ℝ)
    (hSets : ∀ j, sets j ∈ RealIntervalRing.ring)
    (hDisj : Pairwise (fun j l => Disjoint (sets j) (sets l))) :
    HasLaw (fun events : Measure ℝ => fun j => events (sets j))
      (PoissonDeparture.jointCountLaw rate sets) (EquilibriumExponential.sourceLaw rate) := by
  obtain ⟨g, hg, G, hG, hCells⟩ := ring_common_grid sets hSets
  have hRegions : Pairwise (fun j l => Disjoint (region g (G j)) (region g (G l))) := by
    simpa only [hG] using hDisj
  have hLaw := SourceIntervalUnions.joint_count_law hr g hg k G (groups_disjoint hCells hRegions)
  simpa only [hG] using hLaw
end ButterflyQueues.FiniteRealGrid
