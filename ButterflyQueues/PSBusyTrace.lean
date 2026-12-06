module
public import ButterflyQueues.PSBusyTermination
public import ButterflyQueues.PSVirtualInputTimes
public import ButterflyQueues.LCFSTraceTransform
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSBusyTrace
abbrev Point := ℝ × ℝ
abbrev Trace := ℕ × Measure Point

def points {n : ℕ} (v : Fin n → Point) : Measure Point :=
  Measure.sum (fun i : Fin n => Measure.dirac (v i))

theorem points_finite {n : ℕ} (v : Fin n → Point) : IsFiniteMeasure (points v) := by
  unfold points
  rw [Measure.sum_fintype]
  infer_instance

theorem measurable_points (n : ℕ) : Measurable (points : (Fin n → Point) → Measure Point) :=
  FiniteCounting.measurable_sum _ (fun i => Measure.measurable_dirac.comp (measurable_pi_apply i))

def trace (n : ℕ) (data : PSVirtualPattern.Frame n) : Trace :=
  (n + 2, points (PSVirtualPatternPaths.observe n data))

theorem measurable_trace (n : ℕ) : Measurable (trace n) :=
  measurable_const.prodMk ((measurable_points _).comp (PSVirtualPatternPaths.measurable_observe n))

theorem trace_reversed (n : ℕ) (data : PSVirtualPattern.Frame n) :
    trace n (PSVirtualPattern.reverse n data) = LCFSTraceTransform.reverse (trace n data) := by
  have hf := points_finite (PSVirtualPatternPaths.observe n data)
  have hm : Measurable (fun p : Point => ((n + 2 : ℝ) - p.2, (n + 2 : ℝ) - p.1)) := by fun_prop
  apply Prod.ext
  · rfl
  · change points (PSVirtualPatternPaths.observe n (PSVirtualPattern.reverse n data)) =
      LCFSTraceTransform.mirror (((n + 2 : ℕ) : ℝ), points (PSVirtualPatternPaths.observe n data))
    rw [PSVirtualPatternPaths.observe_reversed, LCFSTraceTransform.mirror_eq]
    unfold points PSVirtualPatternPaths.reverseRecords
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [Measure.map_sum hm.aemeasurable]
    simp_rw [Measure.map_dirac' hm]
    simpa only [Function.comp_def, Fin.revPerm_apply] using Measure.sum_comp_equiv
      (Fin.revPerm : Fin (n + 2) ≃ Fin (n + 2))
      (fun i : Fin (n + 2) => Measure.dirac ((n + 2 : ℝ) - (PSVirtualPatternPaths.observe n data i).2,
        (n + 2 : ℝ) - (PSVirtualPatternPaths.observe n data i).1))

def single : Trace := (1, Measure.dirac (0, 1))

theorem single_reversed : LCFSTraceTransform.reverse single = single := by
  unfold LCFSTraceTransform.reverse single
  rw [LCFSTraceTransform.mirror_eq]
  simp [single, Measure.map_dirac']

def component (rate : NNReal) : ℕ → Measure Trace
  | 0 => PSPoissonBusyInput.virtualInputLaw 0 rate Set.univ • Measure.dirac single
  | n + 1 => (PSVirtualPattern.referenceLaw n rate).map (trace n)

def law (rate : NNReal) : Measure Trace := Measure.sum (component rate)

theorem component_mass (rate : NNReal) (m : ℕ) :
    component rate m Set.univ = PSPoissonBusyInput.virtualInputLaw m rate Set.univ := by
  cases m with
  | zero => simp [component]
  | succ n =>
      rw [component, Measure.map_apply (measurable_trace n) MeasurableSet.univ, Set.preimage_univ]
      have he := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) => μ Set.univ)
        (PSVirtualFrameCoordinates.reference_vector_law n rate)
      rw [Measure.map_apply (PSVirtualFrameCoordinates.vector_preserving n).measurable
        MeasurableSet.univ, Set.preimage_univ] at he
      exact he

theorem law_probability {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (law rate) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [component_mass]
  exact PSBusyTermination.virtual_busy_mass_one hr hRate

theorem component_reversed (rate : NNReal) (m : ℕ) :
    (component rate m).map LCFSTraceTransform.reverse = component rate m := by
  cases m with
  | zero =>
      rw [component, Measure.map_smul _ LCFSTraceTransform.measurable_reverse.aemeasurable,
        Measure.map_dirac' LCFSTraceTransform.measurable_reverse, single_reversed]
  | succ n =>
      rw [component, Measure.map_map LCFSTraceTransform.measurable_reverse (measurable_trace n)]
      have he : LCFSTraceTransform.reverse ∘ trace n = trace n ∘ PSVirtualPattern.reverse n :=
        funext (fun data => (trace_reversed n data).symm)
      rw [he, ← Measure.map_map (measurable_trace n) (PSVirtualPattern.measurable_reverse n),
        (PSVirtualPattern.referenceLaw_reverse_preserving n rate).map_eq]

/-- The complete normalized finite PS busy-trace law is reversible,
including single-job busy periods. -/
theorem reverse_preserving (rate : NNReal) :
    MeasurePreserving LCFSTraceTransform.reverse (law rate) (law rate) := by
  refine ⟨LCFSTraceTransform.measurable_reverse, ?_⟩
  rw [law, Measure.map_sum LCFSTraceTransform.measurable_reverse.aemeasurable]
  simp_rw [component_reversed]

theorem component_count (rate : NNReal) (m : ℕ) :
    (component rate m).map Prod.fst =
      PSPoissonBusyInput.virtualInputLaw m rate Set.univ • Measure.dirac (m + 1) := by
  cases m with
  | zero =>
      rw [component, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
      rfl
  | succ n =>
      rw [component, Measure.map_map measurable_fst (measurable_trace n)]
      have hf : Prod.fst ∘ trace n = fun _ => n + 2 := rfl
      rw [hf, Measure.map_const]
      have he := component_mass rate (n + 1)
      rw [component, Measure.map_apply (measurable_trace n) MeasurableSet.univ, Set.preimage_univ] at he
      rw [he]

theorem count_law_sum (rate : NNReal) :
    (law rate).map Prod.fst = Measure.sum (fun m =>
      PSPoissonBusyInput.virtualInputLaw m rate Set.univ • Measure.dirac (m + 1)) := by
  rw [law, Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [component_count]
end ButterflyQueues.PSBusyTrace