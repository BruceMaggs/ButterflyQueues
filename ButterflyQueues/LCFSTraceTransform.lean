module
public import ButterflyQueues.LCFSBranchIntegral
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTraceTransform
abbrev Point := ℝ × ℝ

/-- A measurable total extension of finite-measure operations. Infinite
inputs are mapped to zero; every actual busy-period trace is finite. -/
def cut (μ : Measure Point) : Measure Point :=
  if μ Set.univ < ⊤ then μ else 0

theorem measurable_cut : Measurable cut :=
  Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id measurable_const

theorem cut_finite (μ : Measure Point) : IsFiniteMeasure (cut μ) := by
  unfold cut
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

theorem cut_eq (μ : Measure Point) [IsFiniteMeasure μ] : cut μ = μ :=
  ite_eq_left (measure_lt_top μ Set.univ)

def finitePart (μ : Measure Point) : FiniteMeasure Point := ⟨cut μ, cut_finite μ⟩

theorem measurable_finitePart : Measurable finitePart := measurable_cut.subtype_mk

def finiteDirac (t : ℝ) : FiniteMeasure ℝ := ⟨Measure.dirac t, by infer_instance⟩

theorem measurable_finiteDirac : Measurable finiteDirac := Measure.measurable_dirac.subtype_mk

def transform (f : ℝ × Point → Point) (pair : ℝ × Measure Point) : Measure Point :=
  ((finiteDirac pair.1).toMeasure.prod (finitePart pair.2).toMeasure).map f

theorem measurable_transform {f : ℝ × Point → Point} (hf : Measurable f) :
    Measurable (transform f) :=
  (Measure.measurable_map f hf).comp
    (FiniteMeasure.measurable_fun_prod.comp
      ((measurable_finiteDirac.comp measurable_fst).prodMk (measurable_finitePart.comp measurable_snd)))

theorem transform_eq {f : ℝ × Point → Point} (hf : Measurable f)
    (t : ℝ) (μ : Measure Point) [IsFiniteMeasure μ] :
    transform f (t, μ) = μ.map (fun point => f (t, point)) := by
  change ((Measure.dirac t).prod (cut μ)).map f = _
  rw [cut_eq, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem transform_finite (f : ℝ × Point → Point) (pair : ℝ × Measure Point) :
    IsFiniteMeasure (transform f pair) := by
  unfold transform
  infer_instance

def shiftPoint (pair : ℝ × Point) : Point := (pair.2.1 + pair.1, pair.2.2 + pair.1)
def mirrorPoint (pair : ℝ × Point) : Point := (pair.1 - pair.2.2, pair.1 - pair.2.1)

theorem measurable_shiftPoint : Measurable shiftPoint :=
  (measurable_snd.fst.add measurable_fst).prodMk (measurable_snd.snd.add measurable_fst)

theorem measurable_mirrorPoint : Measurable mirrorPoint :=
  (measurable_fst.sub measurable_snd.snd).prodMk (measurable_fst.sub measurable_snd.fst)

def shift := transform shiftPoint
def mirror := transform mirrorPoint

theorem measurable_shift : Measurable shift := measurable_transform measurable_shiftPoint
theorem measurable_mirror : Measurable mirror := measurable_transform measurable_mirrorPoint

instance shift_isFinite (pair : ℝ × Measure Point) : IsFiniteMeasure (shift pair) :=
  transform_finite shiftPoint pair

instance mirror_isFinite (pair : ℝ × Measure Point) : IsFiniteMeasure (mirror pair) :=
  transform_finite mirrorPoint pair

theorem shift_eq (t : ℝ) (μ : Measure Point) [IsFiniteMeasure μ] :
    shift (t, μ) = μ.map (fun point => (point.1 + t, point.2 + t)) :=
  transform_eq measurable_shiftPoint t μ

theorem mirror_eq (t : ℝ) (μ : Measure Point) [IsFiniteMeasure μ] :
    mirror (t, μ) = μ.map (fun point => (t - point.2, t - point.1)) :=
  transform_eq measurable_mirrorPoint t μ

theorem counting_finite {E : Type*} [MeasurableSpace E] [Inhabited E] (list : List E) :
    IsFiniteMeasure (FiniteCounting.counting list) := by
  induction list with
  | nil => rw [LCFSChildRelabel.counting_nil]; infer_instance
  | cons a rest ih =>
    rw [LCFSChildRelabel.counting_cons]
    have := ih
    infer_instance

def reverse (value : LCFSAssemblyPermutation.Trace) : LCFSAssemblyPermutation.Trace :=
  (value.1, mirror ((value.1 : ℝ), value.2))

theorem measurable_reverse : Measurable reverse :=
  measurable_fst.prodMk (measurable_mirror.comp
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst).prodMk measurable_snd))

theorem mirror_mirror (t : ℝ) (μ : Measure Point) [IsFiniteMeasure μ] :
    mirror (t, mirror (t, μ)) = μ := by
  have : IsFiniteMeasure (mirror (t, μ)) := transform_finite mirrorPoint _
  have hm : Measurable (fun point : Point => (t - point.2, t - point.1)) :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  rw [mirror_eq t (mirror (t, μ)), mirror_eq t μ, Measure.map_map hm hm]
  have hComp : (fun point : Point => (t - point.2, t - point.1)) ∘
      (fun point : Point => (t - point.2, t - point.1)) = id := by
    funext point
    ext <;> simp
  rw [hComp, Measure.map_id]

theorem reverse_reverse (value : LCFSAssemblyPermutation.Trace) [IsFiniteMeasure value.2] :
    reverse (reverse value) = value := by
  change (value.1, mirror ((value.1 : ℝ), mirror ((value.1 : ℝ), value.2))) = value
  rw [mirror_mirror]

theorem actual_trace_finite (tree : LCFSBusyTree.Tree) :
    IsFiniteMeasure (LCFSAssemblyPermutation.trace tree).2 :=
  counting_finite (LCFSTreeMeasurable.points tree)

theorem mirror_shift (μ : Measure Point) [IsFiniteMeasure μ]
    (parent child start finish : ℝ) (hFinish : finish = parent - start - child) :
    shift (finish, mirror (child, μ)) = mirror (parent, shift (start, μ)) := by
  have ha (t : ℝ) : Measurable (fun point : Point => (point.1 + t, point.2 + t)) :=
    (measurable_fst.add_const t).prodMk (measurable_snd.add_const t)
  have hm (t : ℝ) : Measurable (fun point : Point => (t - point.2, t - point.1)) :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  rw [shift_eq, mirror_eq child μ, mirror_eq, shift_eq start μ,
    Measure.map_map (ha finish) (hm child), Measure.map_map (hm parent) (ha start)]
  congr 1
  funext point
  ext <;> simp only [Function.comp_apply] <;> linarith

theorem trace_tree_reverse (tree : LCFSBusyTree.Tree) (h : LCFSBusyTree.Regular tree) :
    LCFSAssemblyPermutation.trace (LCFSBusyTree.reverse tree) =
      reverse (LCFSAssemblyPermutation.trace tree) := by
  have : IsFiniteMeasure (FiniteCounting.counting (LCFSTreeMeasurable.points tree)) := counting_finite _
  have hm : Measurable (fun point : Point =>
      ((LCFSBusyTree.count tree : ℝ) - point.2, (LCFSBusyTree.count tree : ℝ) - point.1)) :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  have hPoints : LCFSTreeMeasurable.points (LCFSBusyTree.reverse tree) =
      (LCFSTreeMeasurable.points tree).map (fun point =>
        ((LCFSBusyTree.count tree : ℝ) - point.2, (LCFSBusyTree.count tree : ℝ) - point.1)) := by
    simp only [LCFSTreeMeasurable.points, LCFSBusyTree.packets_reversal tree h, List.map_map]
    rfl
  apply Prod.ext
  · exact LCFSBusyTree.count_reverse tree
  · change FiniteCounting.counting (LCFSTreeMeasurable.points (LCFSBusyTree.reverse tree)) =
      mirror ((LCFSBusyTree.count tree : ℝ), FiniteCounting.counting (LCFSTreeMeasurable.points tree))
    rw [hPoints, FiniteCounting.counting_map _ _ hm, mirror_eq]

end ButterflyQueues.LCFSTraceTransform
