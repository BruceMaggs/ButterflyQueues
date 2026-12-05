module
public import ButterflyQueues.LCFSServiceClock
public import ButterflyQueues.FiniteCounting
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Sort

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped BigOperators NNReal

namespace ButterflyQueues.LCFSChildRelabel
open LCFSBusyTree

theorem counting_nil {α : Type*} [MeasurableSpace α] [Inhabited α] :
    FiniteCounting.counting ([] : List α) = 0 := by
  simp [FiniteCounting.counting]

theorem counting_cons {α : Type*} [MeasurableSpace α] [Inhabited α] (a : α) (list : List α) :
    FiniteCounting.counting (a :: list) = Measure.dirac a + FiniteCounting.counting list := by
  ext s hs
  rw [add_apply, FiniteCounting.counting, Measure.sum_apply _ hs,
    tsum_eq_zero_add' CompleteLattice.summable]
  simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1
  rw [FiniteCounting.counting, Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  simp only [List.getElem?_cons_succ, Nat.add_one_lt_add_one_iff]

theorem counting_perm {α : Type*} [MeasurableSpace α] [Inhabited α] {left right : List α}
    (h : left.Perm right) : FiniteCounting.counting left = FiniteCounting.counting right := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [counting_cons, counting_cons, ih]
  | swap a b list => simp only [counting_cons]; ac_rfl
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

theorem position_reindex {n : ℕ} (birth work : Fin n → ℝ) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    position (fun j => birth (e j)) (fun j => work (e j)) i = position birth work (e i) := by
  unfold position
  congr 1
  exact Equiv.sum_comp e (fun j => if birth j < birth (e i) then work j else 0)

theorem count_reindex {n : ℕ} (birth : Fin n → unitInterval) (child : Fin n → Tree)
    (e : Equiv.Perm (Fin n)) :
    count (.node n (fun j => birth (e j)) (fun j => child (e j))) = count (.node n birth child) := by
  unfold count
  congr 1
  exact Equiv.sum_comp e (fun i => count (child i))

theorem rootService_reindex {n : ℕ} (birth : Fin n → unitInterval) (child : Fin n → Tree)
    (e : Equiv.Perm (Fin n)) (t : ℝ) :
    rootService (.node n (fun j => birth (e j)) (fun j => child (e j))) t =
      rootService (.node n birth child) t := by
  have hCount := count_reindex birth child e
  have hPosition (i : Fin n) := position_reindex (fun j => (birth j : ℝ))
    (fun j => (count (child j) : ℝ)) e i
  change clip _ t - _ = clip _ t - _
  rw [hCount]
  simp_rw [hPosition]
  congr 1
  exact Equiv.sum_comp e (fun i => clip (count (child i) : ℝ)
    (t - position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i))

/-- Sorting or otherwise relabeling the direct children changes the order
of packet records only. Their arrival epochs, departure epochs, and full
cumulative service functions are preserved together. -/
theorem packets_perm {n : ℕ} (birth : Fin n → unitInterval) (child : Fin n → Tree)
    (e : Equiv.Perm (Fin n)) :
    List.Perm (packets (.node n (fun j => birth (e j)) (fun j => child (e j))))
      (packets (.node n birth child)) := by
  have hRoot : rootService (.node n (fun j => birth (e j)) (fun j => child (e j))) =
      rootService (.node n birth child) := funext (rootService_reindex birth child e)
  have hPosition (i : Fin n) := position_reindex (fun j => (birth j : ℝ))
    (fun j => (count (child j) : ℝ)) e i
  simp only [packets]
  rw [count_reindex, hRoot]
  apply List.Perm.cons
  simp_rw [hPosition]
  let f : Fin n → List Packet := fun i => (packets (child i)).map
    (Packet.shift (position (fun j => (birth j : ℝ)) (fun j => (count (child j) : ℝ)) i))
  have h := e.map_finRange_perm.flatMap_right f
  simpa only [List.flatMap_map, Function.comp_def] using h

theorem points_perm {n : ℕ} (birth : Fin n → unitInterval) (child : Fin n → Tree)
    (e : Equiv.Perm (Fin n)) :
    List.Perm (LCFSTreeMeasurable.points (.node n (fun j => birth (e j)) (fun j => child (e j))))
      (LCFSTreeMeasurable.points (.node n birth child)) := by
  unfold LCFSTreeMeasurable.points
  exact (packets_perm birth child e).map (fun packet : Packet => (packet.arrival, packet.departure))

theorem marked_measure_reindex {n : ℕ} (birth : Fin n → unitInterval) (child : Fin n → Tree)
    (e : Equiv.Perm (Fin n)) :
    FiniteCounting.counting (LCFSTreeMeasurable.points
      (.node n (fun j => birth (e j)) (fun j => child (e j)))) =
      FiniteCounting.counting (LCFSTreeMeasurable.points (.node n birth child)) :=
  counting_perm (points_perm birth child e)

/-- Chronological child labels have sorted marks. Such labels always exist
for a regular node, and choosing them preserves the complete packet data. -/
theorem exists_chronological_relabel {n : ℕ} (birth : Fin n → unitInterval)
    (child : Fin n → Tree) (hb : Function.Injective birth) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (fun i => birth (e i)) ∧
      List.Perm (packets (.node n (fun j => birth (e j)) (fun j => child (e j))))
        (packets (.node n birth child)) := by
  classical
  let values := Finset.univ.image birth
  have hCard : values.card = n := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  let sorted : Fin n ≃o values := values.orderIsoOfFin hCard
  let valueMap (i : Fin n) : values := ⟨birth i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hBij : Function.Bijective valueMap := by
    constructor
    · intro i j h
      exact hb (congrArg Subtype.val h)
    · intro value
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp value.property
      exact ⟨i, Subtype.ext hi⟩
  let assigned : Fin n ≃ values := Equiv.ofBijective valueMap hBij
  let e : Equiv.Perm (Fin n) := sorted.toEquiv.trans assigned.symm
  have hValue (i : Fin n) : birth (e i) = (sorted i).val := by
    have h := assigned.apply_symm_apply (sorted i)
    exact congrArg Subtype.val h
  refine ⟨e, ?_, packets_perm birth child e⟩
  intro i j hij
  change birth (e i) < birth (e j)
  rw [hValue, hValue]
  exact sorted.strictMono hij

end ButterflyQueues.LCFSChildRelabel
