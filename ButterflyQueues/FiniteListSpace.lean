module
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.List.GetD
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory

namespace ButterflyQueues.FiniteListSpace

variable {α β Ω : Type*} [MeasurableSpace α] [Inhabited α]

def code (list : List α) : ℕ × (ℕ → α) := (list.length, fun n => list[n]?.getD default)

scoped instance listMeasurableSpace : MeasurableSpace (List α) := MeasurableSpace.comap (@code α _) inferInstance

open scoped FiniteListSpace

theorem measurable_code : Measurable (@code α _) := comap_measurable _

theorem measurable_length : Measurable (List.length : List α → ℕ) := measurable_code.fst

theorem measurable_getD (n : ℕ) : Measurable (fun list : List α => list[n]?.getD default) :=
  (measurable_pi_apply n).comp measurable_code.snd

theorem measurable_eval [MeasurableSpace Ω] [MeasurableSpace β]
    (f : Ω → ℕ → β) (hf : ∀ n, Measurable (fun ω => f ω n))
    (index : Ω → ℕ) (hIndex : Measurable index) : Measurable (fun ω => f ω (index ω)) := by
  have hEval : Measurable (fun pair : ℕ × Ω => f pair.2 pair.1) := measurable_from_prod_countable_right hf
  exact hEval.comp (hIndex.prodMk measurable_id)

theorem measurable_of_coordinates [MeasurableSpace Ω] (f : Ω → List α)
    (hLength : Measurable (fun ω => (f ω).length))
    (hValue : ∀ n : ℕ, Measurable (fun ω => (f ω)[n]?.getD (default : α))) : Measurable f := by
  have hp : Measurable (fun ω => fun n : ℕ => (f ω)[n]?.getD (default : α)) :=
    measurable_pi_iff.mpr hValue
  exact measurable_comap_iff.mpr (hLength.prodMk hp)

theorem measurable_cons : Measurable (fun pair : α × List α => pair.1 :: pair.2) := by
  apply measurable_of_coordinates
  · exact (measurable_length.comp measurable_snd).add measurable_const
  · intro n
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_getD n).comp measurable_snd

theorem measurable_append : Measurable (fun pair : List α × List α => pair.1 ++ pair.2) := by
  apply measurable_of_coordinates
  · have hLeft : Measurable (fun pair : List α × List α => pair.1.length) := measurable_length.comp measurable_fst
    have hRight : Measurable (fun pair : List α × List α => pair.2.length) := measurable_length.comp measurable_snd
    have hSum : Measurable (fun pair : List α × List α => pair.1.length + pair.2.length) := hLeft.add hRight
    simpa only [List.length_append] using hSum
  · intro n
    have hLeft := (measurable_getD n).comp (measurable_fst : Measurable (Prod.fst : List α × List α → List α))
    have hRight := measurable_eval (fun pair : List α × List α => fun k => pair.2[k]?.getD default)
      (fun k => (measurable_getD k).comp measurable_snd)
      (fun pair => n - pair.1.length)
      ((measurable_of_countable (fun pair : ℕ × ℕ => pair.1 - pair.2)).comp
        (measurable_const.prodMk (measurable_length.comp measurable_fst)))
    have hEq : (fun pair : List α × List α => (pair.1 ++ pair.2)[n]?.getD default) = fun pair =>
        if n < pair.1.length then pair.1[n]?.getD default else pair.2[n - pair.1.length]?.getD default := by
      funext pair
      rw [List.getElem?_append]
      split_ifs <;> rfl
    rw [hEq]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_length.comp measurable_fst)) hLeft hRight

theorem measurable_drop (k : ℕ) : Measurable (List.drop k : List α → List α) := by
  apply measurable_of_coordinates
  · have hLength : Measurable (fun list : List α => list.length - k) :=
      (measurable_of_countable (fun n : ℕ => n - k)).comp (measurable_length (α := α))
    simpa only [List.length_drop] using hLength
  · intro n
    simpa only [List.getElem?_drop] using (measurable_getD (k + n) : Measurable (fun list : List α => list[k + n]?.getD default))

theorem measurable_map [MeasurableSpace Ω] [MeasurableSpace β] [Inhabited β]
    (list : Ω → List α) (hList : Measurable list) (f : Ω → α → β)
    (hf : Measurable (fun pair : Ω × α => f pair.1 pair.2)) :
    Measurable (fun ω => (list ω).map (f ω)) := by
  apply measurable_of_coordinates
  · have hLength : Measurable (fun ω => (list ω).length) := measurable_length.comp hList
    simpa only [List.length_map] using hLength
  · intro n
    have hF := hf.comp (measurable_id.prodMk ((measurable_getD n).comp hList))
    have hEq : (fun ω => ((list ω).map (f ω))[n]?.getD default) = fun ω =>
        if n < (list ω).length then f ω ((list ω)[n]?.getD default) else default := by
      funext ω
      by_cases hn : n < (list ω).length
      · simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some,
          hn, ↓reduceIte]
      · have hNone : (list ω)[n]? = none := List.getElem?_eq_none (by omega)
        simp only [List.getElem?_map, hNone, Option.map_none, Option.getD_none,
          hn, ↓reduceIte]
    rw [hEq]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_length.comp hList)) hF measurable_const

theorem measurable_flatMap_fixed [MeasurableSpace Ω] (indices : List β) (f : Ω → β → List α)
    (hf : ∀ i ∈ indices, Measurable (fun ω => f ω i)) :
    Measurable (fun ω => indices.flatMap (f ω)) := by
  induction indices with
  | nil => exact measurable_const
  | cons i rest ih =>
      exact measurable_append.comp ((hf i (by simp)).prodMk (ih (fun j hj => hf j (by simp [hj]))))

end ButterflyQueues.FiniteListSpace
