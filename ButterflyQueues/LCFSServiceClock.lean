module
public import ButterflyQueues.LCFSTreeMeasurable
public import ButterflyQueues.LCFSResidualStack

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped BigOperators NNReal

namespace ButterflyQueues.LCFSServiceClock
open LCFSBusyTree

/-- Disjoint interruption blocks occur in the same order as their marks
on the parent's own service clock. No ordering of child labels is assumed. -/
theorem position_separated {n : ℕ} (birth work : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ work i) {i j : Fin n} (hij : birth i < birth j) :
    position birth work i + work i ≤ position birth work j := by
  classical
  let before (k : Fin n) := Finset.univ.filter (fun l => birth l < birth k)
  have hi : i ∉ before i := by simp [before]
  have hSubset : insert i (before i) ⊆ before j := by
    intro k hk
    rcases Finset.mem_insert.mp hk with hk | hk
    · subst k; simp [before, hij]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hij⟩
  have hSum : work i + ∑ k ∈ before i, work k ≤ ∑ k ∈ before j, work k := by
    rw [← Finset.sum_insert hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => hw k)
  have hBefore (k : Fin n) :
      (∑ l : Fin n, if birth l < birth k then work l else 0) = ∑ l ∈ before k, work l := by
    exact (Finset.sum_filter ..).symm
  simp only [position, hBefore]
  linarith

/-- While a direct child's busy period runs, the parent's own service
clock is frozen at precisely the mark that initiated that interruption. -/
theorem rootService_during_child {n : ℕ} (birth : Fin n → unitInterval)
    (child : Fin n → Tree) (hb : Function.Injective birth) (i : Fin n) (t : ℝ)
    (hStart : position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i ≤ t)
    (hEnd : t ≤ position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i + count (child i)) :
    rootService (.node n birth child) t = birth i := by
  classical
  let start (j : Fin n) := position (fun k => (birth k : ℝ)) (fun k => (count (child k) : ℝ)) j
  have hNonneg : 0 ≤ t :=
    (LCFSTreeMeasurable.position_nonnegative birth _ (fun j => Nat.cast_nonneg _) i).trans hStart
  have hUpper : t ≤ (count (.node n birth child) : ℝ) := by
    have h := LCFSTreeMeasurable.position_end_le birth _ (fun j => Nat.cast_nonneg (count (child j))) i
    simp only [count, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at *
    exact hEnd.trans h
  have hClip (j : Fin n) : clip (count (child j) : ℝ) (t - start j) =
      if birth j < birth i then (count (child j) : ℝ)
      else if j = i then t - start i else 0 := by
    by_cases hBefore : birth j < birth i
    · have hSep := position_separated (fun k => (birth k : ℝ))
        (fun k => (count (child k) : ℝ)) (fun k => Nat.cast_nonneg _) hBefore
      change start j + (count (child j) : ℝ) ≤ start i at hSep
      simp only [hBefore, ↓reduceIte, clip]
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    · by_cases hEq : j = i
      · subst j
        simp only [lt_self_iff_false, ↓reduceIte, clip]
        rw [max_eq_right (by exact sub_nonneg.mpr hStart), min_eq_right (by linarith)]
      · have hAfter : (birth i : ℝ) < birth j := by
          have hNe : birth j ≠ birth i := fun h => hEq (hb h)
          exact lt_of_le_of_ne (not_lt.mp hBefore)
            (fun h => hNe (Subtype.ext h.symm))
        have hSep := position_separated (fun k => (birth k : ℝ))
          (fun k => (count (child k) : ℝ)) (fun k => Nat.cast_nonneg _) hAfter
        change start i + (count (child i) : ℝ) ≤ start j at hSep
        simp only [hBefore, hEq, ↓reduceIte, clip]
        rw [max_eq_left (by linarith), min_eq_right (Nat.cast_nonneg _)]
  have hBeforeEq (j : Fin n) :
      (birth j < birth i) ↔ ((birth j : ℝ) < (birth i : ℝ)) := Iff.rfl
  have hRemainder : (∑ j : Fin n, if birth j < birth i then (0 : ℝ)
      else if j = i then t - start i else 0) = t - start i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hSum : (∑ j : Fin n, clip (count (child j) : ℝ) (t - start j)) =
      (∑ j : Fin n, if birth j < birth i then (count (child j) : ℝ) else 0) + (t - start i) := by
    simp_rw [hClip]
    calc
      _ = ∑ j : Fin n, ((if birth j < birth i then (count (child j) : ℝ) else 0) +
          (if birth j < birth i then 0 else if j = i then t - start i else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = _ := by rw [Finset.sum_add_distrib, hRemainder]
  change clip (count (.node n birth child) : ℝ) t - _ = _
  rw [show clip (count (.node n birth child) : ℝ) t = t by
    rw [clip, max_eq_right hNonneg, min_eq_right hUpper]]
  change t - (∑ j : Fin n, clip (count (child j) : ℝ) (t - start j)) = _
  rw [hSum]
  dsimp [start, position]
  simp_rw [hBeforeEq]
  ring

/-- Service over all jobs in a busy tree telescopes to its elapsed busy
time. Interruptions transfer capacity between jobs without duplicating it. -/
theorem total_service (tree : Tree) (t : ℝ) :
    ((packets tree).map (fun packet => packet.service t)).sum = clip (count tree : ℝ) t := by
  induction tree generalizing t with
  | node n birth child ih =>
    simp only [packets, List.map_cons, List.sum_cons,
      List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def, Packet.shift]
    change rootService (.node n birth child) t +
      ((List.finRange n).map (fun i => ((packets (child i)).map
        (fun packet => packet.service (t - position (fun j => (birth j : ℝ))
          (fun j => (count (child j) : ℝ)) i))).sum)).sum = _
    simp_rw [ih]
    rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
    unfold rootService
    ring

theorem rootService_before (tree : Tree) (t : ℝ) (ht : t ≤ 0) : rootService tree t = 0 := by
  cases tree with
  | node n birth child =>
    have hTerm (i : Fin n) : clip (count (child i) : ℝ)
        (t - position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i) = 0 := by
      have hPos := LCFSTreeMeasurable.position_nonnegative birth _ (fun j => Nat.cast_nonneg (count (child j))) i
      rw [clip, max_eq_left (by linarith), min_eq_right (Nat.cast_nonneg _)]
    unfold rootService
    simp_rw [hTerm]
    rw [Finset.sum_const_zero, sub_zero, clip, max_eq_left ht, min_eq_right (Nat.cast_nonneg _)]

theorem rootService_after (tree : Tree) (t : ℝ) (ht : (count tree : ℝ) ≤ t) :
    rootService tree t = 1 := by
  cases tree with
  | node n birth child =>
    have hTerm (i : Fin n) : clip (count (child i) : ℝ)
        (t - position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i) = count (child i) := by
      have hBound := LCFSTreeMeasurable.position_end_le birth _ (fun j => Nat.cast_nonneg (count (child j))) i
      simp only [count, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at ht
      have hCount : (0 : ℝ) ≤ count (child i) := Nat.cast_nonneg _
      rw [clip, max_eq_right (by linarith), min_eq_left (by linarith)]
    have hNonneg : 0 ≤ t := (Nat.cast_nonneg _).trans ht
    unfold rootService
    simp_rw [hTerm]
    rw [clip, max_eq_right hNonneg, min_eq_left ht]
    simp only [count, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    ring

/-- Every packet record has zero service before arrival and unit service
after departure. This connects its lifetime marks to its cumulative service. -/
theorem packet_service_endpoints (tree : Tree) : ∀ packet ∈ packets tree,
    (∀ t ≤ packet.arrival, packet.service t = 0) ∧
      (∀ t, packet.departure ≤ t → packet.service t = 1) := by
  induction tree with
  | node n birth child ih =>
    intro packet hPacket
    rcases List.mem_cons.mp hPacket with hRoot | hChild
    · subst packet
      exact ⟨rootService_before (.node n birth child), rootService_after (.node n birth child)⟩
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hChild
      obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hi
      subst packet
      have h := ih i p hp
      constructor
      · intro t ht
        apply h.1 (t - _) (by change t ≤ p.arrival + _ at ht; linarith)
      · intro t ht
        apply h.2 (t - _) (by change p.departure + _ ≤ t at ht; linarith)

end ButterflyQueues.LCFSServiceClock
