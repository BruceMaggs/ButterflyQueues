module
public import ButterflyQueues.LCFSDecode
public import ButterflyQueues.FiniteListSpace

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped BigOperators ButterflyQueues.FiniteListSpace

namespace ButterflyQueues.LCFSTreeMeasurable
open LCFSBusyTree LCFSDecode

noncomputable def points (tree : Tree) : List (ℝ × ℝ) := (packets tree).map (fun packet => (packet.arrival, packet.departure))

noncomputable def code (tree : Tree) : ℕ × List (ℝ × ℝ) := (count tree, points tree)

instance : Inhabited Tree := ⟨leaf⟩
noncomputable instance : MeasurableSpace Tree := MeasurableSpace.comap code inferInstance

theorem measurable_code : Measurable code := comap_measurable _
theorem measurable_count : Measurable count := measurable_code.fst
theorem measurable_points : Measurable points := measurable_code.snd

theorem points_node (n : ℕ) (birth : Fin n → unitInterval) (child : Fin n → Tree) :
    points (.node n birth child) = (0, (count (.node n birth child) : ℝ)) ::
      (List.finRange n).flatMap (fun i => (points (child i)).map (fun p =>
        (p.1 + position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i,
         p.2 + position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i))) := by
  simp only [points, packets, List.map_cons, List.map_flatMap, List.map_map, Packet.shift]
  rfl

theorem measurable_position {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (birth work : Ω → Fin n → ℝ) (hb : ∀ i, Measurable (fun ω => birth ω i))
    (hw : ∀ i, Measurable (fun ω => work ω i)) (i : Fin n) :
    Measurable (fun ω => position (birth ω) (work ω) i) := by
  exact (hb i).add (Finset.measurable_sum _ (fun j _ =>
    Measurable.ite (measurableSet_lt (hb j) (hb i)) (hw j) measurable_const))

theorem measurable_node (n : ℕ) :
    Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) => LCFSBusyTree.Tree.node n pair.1 pair.2) := by
  have hChild (i : Fin n) : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) => pair.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hBirth (i : Fin n) : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) => (pair.1 i : ℝ)) :=
    measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_fst)
  have hWork (i : Fin n) : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) => (count (pair.2 i) : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_count.comp (hChild i))
  have hCount : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) => count (.node n pair.1 pair.2)) :=
    measurable_const.add (Finset.measurable_sum _ (fun i _ => measurable_count.comp (hChild i)))
  have hOffset (i : Fin n) : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) =>
      position (fun j => (pair.1 j : ℝ)) (fun j => (count (pair.2 j) : ℝ)) i) :=
    measurable_position _ _ hBirth hWork i
  have hChildren : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) =>
      (List.finRange n).flatMap (fun i => (points (pair.2 i)).map (fun p =>
        (p.1 + position (fun j => (pair.1 j : ℝ)) (fun j => (count (pair.2 j) : ℝ)) i,
         p.2 + position (fun j => (pair.1 j : ℝ)) (fun j => (count (pair.2 j) : ℝ)) i)))) := by
    apply FiniteListSpace.measurable_flatMap_fixed
    intro i _
    exact FiniteListSpace.measurable_map _ (measurable_points.comp (hChild i)) _
      ((measurable_snd.fst.add ((hOffset i).comp measurable_fst)).prodMk
        (measurable_snd.snd.add ((hOffset i).comp measurable_fst)))
  have hPoints : Measurable (fun pair : (Fin n → unitInterval) × (Fin n → Tree) => points (.node n pair.1 pair.2)) := by
    simp_rw [points_node]
    exact FiniteListSpace.measurable_cons.comp
      ((measurable_const.prodMk ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hCount)).prodMk hChildren)
  exact measurable_comap_iff.mpr (hCount.prodMk hPoints)

theorem measurable_push_fixed (arity : ℕ) :
    Measurable (fun pair : (ℕ → unitInterval) × List Tree => push arity pair.1 pair.2) := by
  have hNode : Measurable (fun pair : (ℕ → unitInterval) × List Tree =>
      LCFSBusyTree.Tree.node arity (fun i => pair.1 i.val) (fun i => pair.2[i.val]?.getD leaf)) :=
    (measurable_node arity).comp
      ((measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.val).comp measurable_fst)).prodMk
        (measurable_pi_iff.mpr (fun i => (FiniteListSpace.measurable_getD i.val).comp measurable_snd)))
  exact FiniteListSpace.measurable_cons.comp (hNode.prodMk ((FiniteListSpace.measurable_drop arity).comp measurable_snd))

theorem measurable_push :
    Measurable (fun pair : ℕ × (ℕ → unitInterval) × List Tree => push pair.1 pair.2.1 pair.2.2) :=
  FiniteListSpace.measurable_eval _ (fun k => (measurable_push_fixed k).comp measurable_snd) _ measurable_fst

abbrev Data := (ℕ → ℕ) × (ℕ → ℕ → unitInterval)

theorem measurable_decodeList (indices : List ℕ) :
    Measurable (fun data : Data => decodeList data.1 data.2 indices) := by
  induction indices with
  | nil => exact measurable_const
  | cons i rest ih =>
      exact measurable_push.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp measurable_snd).prodMk ih))

theorem measurable_tree (length : Data → ℕ) (hLength : Measurable length) :
    Measurable (fun data : Data => tree data.1 data.2 (length data)) := by
  have hDecode : Measurable (fun data : Data => decode data.1 data.2 (length data)) :=
    FiniteListSpace.measurable_eval _ (fun n => measurable_decodeList (List.range n)) length hLength
  have hGet : Measurable (fun data : Data => (decode data.1 data.2 (length data))[0]?.getD leaf) :=
    (FiniteListSpace.measurable_getD 0).comp hDecode
  convert hGet using 1
  funext data
  unfold tree
  cases decode data.1 data.2 (length data) <;> rfl

theorem points_length (tree : Tree) : (points tree).length = count tree := by
  induction tree with
  | node n birth child ih =>
      rw [points_node]
      simp only [List.length_cons, List.length_flatMap, List.length_map]
      simp_rw [ih]
      rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
      rw [count, Nat.add_comm]

theorem position_nonnegative {n : ℕ} (birth : Fin n → unitInterval) (work : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ work i) (i : Fin n) :
    0 ≤ position (fun j => (birth j : ℝ)) work i := by
  apply add_nonneg (birth i).property.1
  exact Finset.sum_nonneg (fun j _ => by split_ifs; exact hw j; exact le_rfl)

theorem position_end_le {n : ℕ} (birth : Fin n → unitInterval) (work : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ work i) (i : Fin n) :
    position (fun j => (birth j : ℝ)) work i + work i ≤ 1 + ∑ j, work j := by
  classical
  have hTerm (j : Fin n) : (if (birth j : ℝ) < birth i then work j else 0) +
      (if j = i then work j else 0) ≤ work j := by
    by_cases h : j = i
    · subst j
      simp
    · simp only [h, ↓reduceIte, add_zero]
      split_ifs
      · exact le_rfl
      · exact hw j
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hTerm j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hSum
  unfold position
  linarith [(birth i).property.2]

theorem points_support (tree : Tree) :
    ∀ point ∈ points tree, 0 ≤ point.1 ∧ point.1 < point.2 ∧ point.2 ≤ (count tree : ℝ) := by
  induction tree with
  | node n birth child ih =>
      intro point hp
      rw [points_node] at hp
      rcases List.mem_cons.mp hp with hRoot | hChild
      · subst point
        refine ⟨le_rfl, ?_, le_rfl⟩
        change (0 : ℝ) < (count (.node n birth child) : ℝ)
        exact_mod_cast count_positive (.node n birth child)
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hChild
        obtain ⟨p, hpMem, hEq⟩ := List.mem_map.mp hi
        subst point
        have hChild := ih i p hpMem
        have hNonneg := position_nonnegative birth (fun j => (count (child j) : ℝ))
          (fun j => Nat.cast_nonneg _) i
        have hBound := position_end_le birth (fun j => (count (child j) : ℝ))
          (fun j => Nat.cast_nonneg _) i
        simp only [count, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at *
        constructor
        · linarith [hChild.1]
        · constructor
          · linarith [hChild.2.1]
          · linarith [hChild.2.2]

end ButterflyQueues.LCFSTreeMeasurable
