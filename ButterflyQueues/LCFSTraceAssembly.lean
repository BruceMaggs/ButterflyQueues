module
public import ButterflyQueues.LCFSTraceTransform

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTraceAssembly
open LCFSAssemblyPermutation LCFSTraceTransform

abbrev Vector (n : ℕ) := (Fin n → unitInterval) × (Fin n → Trace)

def total {n : ℕ} (data : Vector n) : ℕ := 1 + ∑ i : Fin n, (data.2 i).1

def position {n : ℕ} (data : Vector n) (i : Fin n) : ℝ :=
  LCFSBusyTree.position (fun j => (data.1 j : ℝ)) (fun j => ((data.2 j).1 : ℝ)) i

/-- Assembly uses only each child's work count and packet measure. -/
def assembleN (n : ℕ) (data : Vector n) : Trace :=
  (total data, Measure.dirac ((0 : ℝ), (total data : ℝ)) +
    ∑ i : Fin n, shift (position data i, (data.2 i).2))

theorem measurable_total (n : ℕ) : Measurable (total : Vector n → ℕ) :=
  measurable_const.add (Finset.measurable_sum _
    (fun i _ => ((measurable_pi_apply i).comp measurable_snd).fst))

theorem measurable_position (n : ℕ) (i : Fin n) : Measurable (fun data : Vector n => position data i) :=
  LCFSTreeMeasurable.measurable_position _ _
    (fun j => measurable_subtypeVal.comp ((measurable_pi_apply j).comp measurable_fst))
    (fun j => (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (((measurable_pi_apply j).comp measurable_snd).fst)) i

theorem measurable_assembleN (n : ℕ) : Measurable (assembleN n) := by
  have hRoot : Measurable (fun data : Vector n => Measure.dirac ((0 : ℝ), (total data : ℝ))) :=
    Measure.measurable_dirac.comp (measurable_const.prodMk
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_total n)))
  have hShift (i : Fin n) : Measurable (fun data : Vector n => shift (position data i, (data.2 i).2)) :=
    measurable_shift.comp ((measurable_position n i).prodMk
      (((measurable_pi_apply i).comp measurable_snd).snd))
  have hSum : Measurable (fun data : Vector n => ∑ i : Fin n, shift (position data i, (data.2 i).2)) :=
    Finset.measurable_sum Finset.univ (fun i _ => hShift i)
  have hMeasure : Measurable (fun data : Vector n => Measure.dirac ((0 : ℝ), (total data : ℝ)) +
      ∑ i : Fin n, shift (position data i, (data.2 i).2)) := hRoot.add hSum
  exact (measurable_total n).prodMk hMeasure

theorem counting_append {E : Type*} [MeasurableSpace E] [Inhabited E] (left right : List E) :
    FiniteCounting.counting (left ++ right) = FiniteCounting.counting left + FiniteCounting.counting right := by
  induction left with
  | nil => simp only [List.nil_append, LCFSChildRelabel.counting_nil, zero_add]
  | cons a rest ih =>
    rw [List.cons_append, LCFSChildRelabel.counting_cons, ih, LCFSChildRelabel.counting_cons, add_assoc]

theorem counting_flatMap {I E : Type*} [MeasurableSpace E] [Inhabited E]
    (indices : List I) (f : I → List E) :
    FiniteCounting.counting (indices.flatMap f) = (indices.map (fun i => FiniteCounting.counting (f i))).sum := by
  induction indices with
  | nil => exact LCFSChildRelabel.counting_nil
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, counting_append, ih]

theorem assembleN_tree (n : ℕ) (birth : Fin n → unitInterval) (child : Fin n → LCFSBusyTree.Tree) :
    assembleN n (birth, fun i => trace (child i)) = trace (.node n birth child) := by
  have hCount : total (birth, fun i => trace (child i)) = LCFSBusyTree.count (.node n birth child) := rfl
  apply Prod.ext
  · exact hCount
  · change Measure.dirac _ + _ = FiniteCounting.counting (LCFSTreeMeasurable.points (.node n birth child))
    rw [LCFSTreeMeasurable.points_node, LCFSChildRelabel.counting_cons, counting_flatMap]
    congr 1
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    have : IsFiniteMeasure (trace (child i)).2 := actual_trace_finite (child i)
    rw [FiniteCounting.counting_map _ _
      ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _)), shift_eq]
    rfl

abbrev Children := List (unitInterval × Trace)

def vectorN (n : ℕ) (children : Children) : Vector n :=
  (fun i => (children[i.val]?.getD default).1, fun i => (children[i.val]?.getD default).2)

theorem measurable_vectorN (n : ℕ) : Measurable (vectorN n) :=
  (measurable_pi_iff.mpr (fun i : Fin n => (FiniteListSpace.measurable_getD i.val).fst)).prodMk
    (measurable_pi_iff.mpr (fun i : Fin n => (FiniteListSpace.measurable_getD i.val).snd))

def assemble (children : Children) : Trace := assembleN children.length (vectorN children.length children)

theorem measurable_assemble : Measurable assemble :=
  FiniteListSpace.measurable_eval _ (fun n => (measurable_assembleN n).comp (measurable_vectorN n))
    List.length FiniteListSpace.measurable_length

def liftChildren (children : LCFSTreeParser.Children) : Children :=
  children.map (fun pair => (pair.1, trace pair.2))

theorem measurable_liftChildren : Measurable liftChildren :=
  FiniteListSpace.measurable_map _ measurable_id _
    (measurable_snd.fst.prodMk (measurable_trace.comp measurable_snd.snd))

/-- The measurable trace-only assembly is exactly the parser's tree
assembly after forgetting child identities and packet-record ordering. -/
theorem assemble_liftChildren (children : LCFSTreeParser.Children) :
    assemble (liftChildren children) = trace (LCFSTreeParser.assemble children) := by
  rw [LCFSAssemblyPermutation.assemble_eq_get]
  have hVector : vectorN children.length (liftChildren children) =
      ((fun i : Fin children.length => (children.get i).1),
        fun i : Fin children.length => trace (children.get i).2) := by
    apply Prod.ext <;> funext i <;>
      simp [vectorN, liftChildren, List.get_eq_getElem]
  change assembleN (liftChildren children).length (vectorN (liftChildren children).length (liftChildren children)) = _
  have hLen : (liftChildren children).length = children.length := List.length_map _
  rw [hLen]
  rw [hVector]
  exact assembleN_tree _ _ _

theorem pattern_map_probability {E F : Type*} [MeasurableSpace E] [Inhabited E]
    [MeasurableSpace F] [Inhabited F] (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → F) (hf : Measurable f) :
    (PoissonPattern.law rate μ).map (List.map f) = PoissonPattern.law rate (μ.map f) := by
  have hList : Measurable (List.map f) :=
    FiniteListSpace.measurable_map _ measurable_id _ (hf.comp measurable_snd)
  have hPi : MeasurePreserving (fun marks : ℕ → E => fun k => f (marks k))
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => μ.map f)) :=
    ⟨measurable_pi_iff.mpr (fun k => hf.comp (measurable_pi_apply k)),
      Measure.infinitePi_map_pi _ (fun _ => hf)⟩
  have hCloud : MeasurePreserving (fun sample : ℕ × (ℕ → E) =>
      (sample.1, fun k => f (sample.2 k))) (PoissonCloud.law rate μ) (PoissonCloud.law rate (μ.map f)) :=
    (MeasurePreserving.id (poissonMeasure rate)).prod hPi
  rw [← PoissonPattern.encoded_cloud_law rate μ, Measure.map_map hList PoissonPattern.measurable_encode,
    ← PoissonPattern.encoded_cloud_law rate (μ.map f), ← hCloud.map_eq,
    Measure.map_map PoissonPattern.measurable_encode hCloud.measurable]
  congr 1
  funext sample
  simp [PoissonPattern.encode, PoissonPattern.takeMarks, PoissonPattern.vectorList,
    List.map_ofFn, Function.comp_def]

/-- The concrete trace law is a fixed point of an assembly operator on
child traces alone, without retaining a representative child tree. -/
theorem concrete_trace_fixed_point {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSParsedTree.law (rate : ℝ)).map trace =
      (PoissonPattern.law rate ((volume : Measure unitInterval).prod
        ((LCFSParsedTree.law (rate : ℝ)).map trace))).map assemble := by
  have : IsProbabilityMeasure (LCFSParsedTree.law (rate : ℝ)) := LCFSParsedTree.law_probability hr
  let markMap : unitInterval × LCFSBusyTree.Tree → unitInterval × Trace :=
    fun pair => (pair.1, trace pair.2)
  have hMark : Measurable markMap := measurable_fst.prodMk (measurable_trace.comp measurable_snd)
  have hp : MeasurePreserving trace (LCFSParsedTree.law (rate : ℝ))
      ((LCFSParsedTree.law (rate : ℝ)).map trace) := ⟨measurable_trace, rfl⟩
  have hProd := (MeasurePreserving.id (volume : Measure unitInterval)).prod hp
  have hPattern : (PoissonPattern.law rate ((volume : Measure unitInterval).prod (LCFSParsedTree.law (rate : ℝ)))).map
      liftChildren = PoissonPattern.law rate ((volume : Measure unitInterval).prod
        ((LCFSParsedTree.law (rate : ℝ)).map trace)) := by
    change (PoissonPattern.law rate _).map (List.map markMap) = _
    rw [pattern_map_probability rate _ markMap hMark]
    rw [show (((volume : Measure unitInterval).prod (LCFSParsedTree.law (rate : ℝ))).map markMap) =
      (volume : Measure unitInterval).prod ((LCFSParsedTree.law (rate : ℝ)).map trace) from hProd.map_eq]
  rw [← hPattern, Measure.map_map measurable_assemble measurable_liftChildren,
    LCFSBranchIntegral.trace_branching_law hr hRate]
  congr 1
  funext children
  exact (assemble_liftChildren children).symm

instance assembleN_finite (n : ℕ) (data : Vector n) : IsFiniteMeasure (assembleN n data).2 := by
  change IsFiniteMeasure (Measure.dirac ((0 : ℝ), (total data : ℝ)) +
    ∑ i : Fin n, shift (position data i, (data.2 i).2))
  infer_instance

def reverseVector {n : ℕ} (data : Vector n) : Vector n :=
  (fun i => unitInterval.symm (data.1 i), fun i => LCFSTraceTransform.reverse (data.2 i))

theorem total_reverseVector {n : ℕ} (data : Vector n) : total (reverseVector data) = total data := rfl

theorem position_reverseVector {n : ℕ} (data : Vector n) (hi : Function.Injective data.1) (i : Fin n) :
    position (reverseVector data) i = (total data : ℝ) - position data i - ((data.2 i).1 : ℝ) := by
  have hBirth : Function.Injective (fun j => (data.1 j : ℝ)) := Subtype.val_injective.comp hi
  simpa only [position, reverseVector, unitInterval.coe_symm_eq, LCFSTraceTransform.reverse,
    total, Nat.cast_add, Nat.cast_one, Nat.cast_sum] using
    LCFSBusyTree.position_reversal (fun j => (data.1 j : ℝ)) (fun j => ((data.2 j).1 : ℝ)) hBirth i

/-- Reversing the parent's finite trace is the same as reflecting every
service-time mark and reversing every child trace. Distinct marks ensure
the chronological offsets reflect correctly. -/
theorem assembleN_reverse {n : ℕ} (data : Vector n) (hi : Function.Injective data.1)
    (hf : ∀ i, IsFiniteMeasure (data.2 i).2) :
    assembleN n (reverseVector data) = LCFSTraceTransform.reverse (assembleN n data) := by
  have hm : Measurable (fun point : Point => ((total data : ℝ) - point.2, (total data : ℝ) - point.1)) :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  apply Prod.ext
  · exact total_reverseVector data
  · change Measure.dirac ((0 : ℝ), (total (reverseVector data) : ℝ)) +
      ∑ i : Fin n, shift (position (reverseVector data) i, ((reverseVector data).2 i).2) =
        mirror ((total data : ℝ), (assembleN n data).2)
    rw [total_reverseVector, mirror_eq]
    change Measure.dirac ((0 : ℝ), (total data : ℝ)) + _ =
      (Measure.dirac ((0 : ℝ), (total data : ℝ)) + ∑ i : Fin n, shift (position data i, (data.2 i).2)).map _
    rw [Measure.map_add _ _ hm, Measure.map_dirac' hm,
      Measure.map_finset_sum' hm.aemeasurable]
    simp only [sub_self, sub_zero]
    apply congrArg (fun μ : Measure Point => Measure.dirac ((0 : ℝ), (total data : ℝ)) + μ)
    apply Finset.sum_congr rfl
    intro i _
    have := hf i
    change shift (position (reverseVector data) i, mirror (((data.2 i).1 : ℝ), (data.2 i).2)) = _
    rw [LCFSTraceTransform.mirror_shift _ _ _ _ _ (position_reverseVector data hi i), mirror_eq]

def reverseMark (pair : unitInterval × Trace) : unitInterval × Trace :=
  (unitInterval.symm pair.1, LCFSTraceTransform.reverse pair.2)

theorem measurable_reverseMark : Measurable reverseMark :=
  (unitInterval.continuous_symm.measurable.comp measurable_fst).prodMk
    (LCFSTraceTransform.measurable_reverse.comp measurable_snd)

def reverseChildren (children : Children) : Children := children.map reverseMark

theorem measurable_reverseChildren : Measurable reverseChildren :=
  FiniteListSpace.measurable_map _ measurable_id _ (measurable_reverseMark.comp measurable_snd)

theorem assemble_reverseChildren (children : Children)
    (hi : Function.Injective (vectorN children.length children).1)
    (hf : ∀ i : Fin children.length, IsFiniteMeasure ((vectorN children.length children).2 i).2) :
    assemble (reverseChildren children) = LCFSTraceTransform.reverse (assemble children) := by
  have hLen : (reverseChildren children).length = children.length := List.length_map _
  change assembleN (reverseChildren children).length
    (vectorN (reverseChildren children).length (reverseChildren children)) = _
  rw [hLen]
  have hVector : vectorN children.length (reverseChildren children) =
      reverseVector (vectorN children.length children) := by
    apply Prod.ext <;> funext i <;>
      simp [vectorN, reverseChildren, reverseMark, reverseVector]
  rw [hVector]
  exact assembleN_reverse _ hi hf

end ButterflyQueues.LCFSTraceAssembly
