module
public import ButterflyQueues.LCFSTraceAssembly

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChildPlacement
open LCFSTreeParser LCFSAssemblyPermutation LCFSTraceTransform

def childAt (children : LCFSTreeParser.Children) (i : Fin children.length) : unitInterval × LCFSBusyTree.Tree :=
  children[i.val]?.getD default

def work (children : LCFSTreeParser.Children) : ℝ :=
  ∑ i : Fin children.length, (LCFSBusyTree.count (childAt children i).2 : ℝ)

def offset (children : LCFSTreeParser.Children) (i : Fin children.length) : ℝ :=
  LCFSBusyTree.position (fun j => ((childAt children j).1 : ℝ))
    (fun j => (LCFSBusyTree.count (childAt children j).2 : ℝ)) i

def descendants (start : ℝ) (children : LCFSTreeParser.Children) : Measure Point :=
  ∑ i : Fin children.length, shift (start + offset children i, (trace (childAt children i).2).2)

theorem work_nil : work [] = 0 := by simp [work]
theorem descendants_nil (start : ℝ) : descendants start [] = 0 := by simp [descendants]

theorem count_assemble (children : LCFSTreeParser.Children) :
    (LCFSBusyTree.count (assemble children) : ℝ) = 1 + work children := by
  simp only [assemble, nodeN, LCFSBusyTree.count, Nat.cast_add, Nat.cast_one, Nat.cast_sum, work, childAt]

theorem childAt_mem (children : LCFSTreeParser.Children) (i : Fin children.length) :
    childAt children i ∈ children := by
  simp only [childAt, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  exact List.getElem_mem i.isLt

theorem offset_cons_zero (birth : unitInterval) (tree : LCFSBusyTree.Tree)
    (children : LCFSTreeParser.Children)
    (h : ∀ item ∈ children, (item.1 : ℝ) < (birth : ℝ)) :
    offset ((birth, tree) :: children) 0 = (birth : ℝ) + work children := by
  simp only [offset, LCFSBusyTree.position, childAt, List.length_cons, List.getElem?_cons_zero, Option.getD_some,
    Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.sum_univ_succ, zero_add, Fin.val_succ,
    List.getElem?_cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := h (childAt children i) (childAt_mem children i)
  exact ite_eq_left hi

theorem offset_cons_succ (birth : unitInterval) (tree : LCFSBusyTree.Tree)
    (children : LCFSTreeParser.Children)
    (h : ∀ item ∈ children, (item.1 : ℝ) < (birth : ℝ)) (i : Fin children.length) :
    offset ((birth, tree) :: children) i.succ = offset children i := by
  have hi := h (childAt children i) (childAt_mem children i)
  change ((children[i.val]?.getD default).1 : ℝ) < (birth : ℝ) at hi
  simp only [offset, LCFSBusyTree.position, childAt, List.length_cons, Fin.val_succ, List.getElem?_cons_succ,
    Fin.sum_univ_succ, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some]
  rw [ite_eq_right (not_lt.mpr hi.le), zero_add]

/-- The most recently completed child starts after all previously
completed child work, at its parent's saved own-service birth mark. -/
theorem descendants_cons (start : ℝ) (birth : unitInterval) (tree : LCFSBusyTree.Tree)
    (children : LCFSTreeParser.Children)
    (h : ∀ item ∈ children, (item.1 : ℝ) < (birth : ℝ)) :
    descendants start ((birth, tree) :: children) =
      shift (start + (birth : ℝ) + work children, (trace tree).2) + descendants start children := by
  rw [descendants]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  have hHead : childAt ((birth, tree) :: children) 0 = (birth, tree) := rfl
  simp only [hHead, offset_cons_zero birth tree children h]
  rw [← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [offset_cons_succ birth tree children h i]
  rfl

theorem work_cons (birth : unitInterval) (tree : LCFSBusyTree.Tree) (children : LCFSTreeParser.Children) :
    work ((birth, tree) :: children) = (LCFSBusyTree.count tree : ℝ) + work children := by
  simp only [work, List.length_cons, Fin.sum_univ_succ, childAt, Fin.val_zero, Fin.val_succ,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

instance descendants_finite (start : ℝ) (children : LCFSTreeParser.Children) :
    IsFiniteMeasure (descendants start children) := by unfold descendants; infer_instance

theorem trace_assemble_measure (children : LCFSTreeParser.Children) :
    (trace (assemble children)).2 =
      Measure.dirac ((0 : ℝ), (LCFSBusyTree.count (assemble children) : ℝ)) + descendants 0 children := by
  unfold descendants
  simp only [zero_add]
  exact (congrArg Prod.snd (LCFSTraceAssembly.assembleN_tree children.length
    (fun i => (childAt children i).1) (fun i => (childAt children i).2))).symm

theorem shift_add (start : ℝ) (μ ν : Measure Point) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    shift (start, μ + ν) = shift (start, μ) + shift (start, ν) := by
  have hm : Measurable (fun point : Point => (point.1 + start, point.2 + start)) :=
    (measurable_fst.add_const start).prodMk (measurable_snd.add_const start)
  rw [shift_eq, shift_eq start μ, shift_eq start ν, Measure.map_add _ _ hm]

theorem shift_dirac (start : ℝ) (point : Point) :
    shift (start, Measure.dirac point) = Measure.dirac (point.1 + start, point.2 + start) := by
  rw [shift_eq, Measure.map_dirac' ((measurable_fst.add_const start).prodMk (measurable_snd.add_const start))]

theorem shift_shift (outer inner : ℝ) (μ : Measure Point) [IsFiniteMeasure μ] :
    shift (outer, shift (inner, μ)) = shift (outer + inner, μ) := by
  have hm (start : ℝ) : Measurable (fun point : Point => (point.1 + start, point.2 + start)) :=
    (measurable_fst.add_const start).prodMk (measurable_snd.add_const start)
  rw [shift_eq, shift_eq inner μ, shift_eq (outer + inner) μ,
    Measure.map_map (hm outer) (hm inner)]
  congr 1
  funext point
  ext <;> simp only [Function.comp_apply] <;> ring

theorem shift_descendants (outer inner : ℝ) (children : LCFSTreeParser.Children) :
    shift (outer, descendants inner children) = descendants (outer + inner) children := by
  have hm : Measurable (fun point : Point => (point.1 + outer, point.2 + outer)) :=
    (measurable_fst.add_const outer).prodMk (measurable_snd.add_const outer)
  rw [shift_eq]
  unfold descendants
  rw [Measure.map_finset_sum' hm.aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  have : IsFiniteMeasure (trace (childAt children i).2).2 := actual_trace_finite _
  rw [← shift_eq, shift_shift]
  rw [add_assoc]

/-- The assembled child tree, shifted to its actual birth epoch, consists
of the child's own lifetime plus all of its already completed descendants. -/
theorem shifted_tree (start : ℝ) (children : LCFSTreeParser.Children) :
    shift (start, (trace (assemble children)).2) =
      Measure.dirac (start, start + (LCFSBusyTree.count (assemble children) : ℝ)) +
        descendants start children := by
  rw [trace_assemble_measure, shift_add, shift_dirac, shift_descendants]
  simp only [zero_add, add_zero, add_comm (LCFSBusyTree.count (assemble children) : ℝ) start]

end ButterflyQueues.LCFSChildPlacement
