module
public import ButterflyQueues.FiniteListSpace
public import Mathlib.MeasureTheory.Measure.GiryMonad

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped ButterflyQueues.FiniteListSpace

namespace ButterflyQueues.FiniteCounting

variable {α β Ω : Type*} [MeasurableSpace α] [Inhabited α]

noncomputable def counting (list : List α) : Measure α :=
  Measure.sum (fun n : ℕ => if n < list.length then Measure.dirac (list[n]?.getD default) else 0)

theorem measurable_counting : Measurable (@counting α _ _) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [counting, Measure.sum_apply _ hs]
  apply Measurable.tsum
  intro n
  have hMeasure : Measurable (fun list : List α =>
      if n < list.length then Measure.dirac (list[n]?.getD default) else (0 : Measure α)) :=
    Measurable.ite (measurableSet_lt measurable_const FiniteListSpace.measurable_length)
      (Measure.measurable_dirac.comp (FiniteListSpace.measurable_getD n)) measurable_const
  exact (Measure.measurable_coe hs).comp hMeasure

theorem counting_map [MeasurableSpace β] [Inhabited β] (list : List α) (f : α → β) (hf : Measurable f) :
    counting (list.map f) = (counting list).map f := by
  rw [counting, counting, Measure.map_sum hf.aemeasurable]
  apply congrArg Measure.sum
  funext n
  by_cases hn : n < list.length
  · simp only [List.length_map, hn, ↓reduceIte, List.getElem?_map,
      List.getElem?_eq_getElem hn, Option.map_some, Option.getD_some, Measure.map_dirac' hf]
  · simp only [List.length_map, hn, ↓reduceIte, Measure.map_zero]

theorem measurable_sum {ι : Type*} [Countable ι] [MeasurableSpace Ω]
    (measures : Ω → ι → Measure α) (hm : ∀ i, Measurable (fun ω => measures ω i)) :
    Measurable (fun ω => Measure.sum (measures ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum (fun i => (Measure.measurable_coe hs).comp (hm i))

end ButterflyQueues.FiniteCounting
