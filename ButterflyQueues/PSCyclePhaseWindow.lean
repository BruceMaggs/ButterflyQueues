module
public import ButterflyQueues.PSCycleProjection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSCyclePhaseWindow
open PSCycleGeometry PSCycleWindow PSCycleProjection

theorem translate_comp (s t : ℝ) (μ : Measure ℝ) :
    translate s (translate t μ) = translate (s + t) μ := by
  unfold translate
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  exact (add_assoc _ _ _).symm

theorem restrict_translate (s L U : ℝ) (μ : Measure ℝ) :
    (translate s μ).restrict (Ioc (s + L) (s + U)) = translate s (μ.restrict (Ioc L U)) := by
  unfold translate
  rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc]
  have he : (fun x : ℝ => s + x) ⁻¹' Ioc (s + L) (s + U) = Ioc L U := by
    ext x
    simp
  rw [he]

theorem observed_phase (arrival : Bool) (data : PSRawCycles.Base) (phase : ℝ) :
    (PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival) =
      translate (-phase) ((PSCycles.observe (PSRawCycles.record data, 0)).map (coordinate arrival)) := by
  have he := PSCycles.observe_phase (PSRawCycles.record data) 0 phase
  rw [zero_add] at he
  rw [he]
  unfold LCFSCycles.moveOrigin translate
  rw [Measure.map_map (measurable_coordinate arrival) (LCFSCycles.measurable_moveEvent phase),
    Measure.map_map (by fun_prop) (measurable_coordinate arrival)]
  congr 1
  funext p
  cases arrival <;> simp [coordinate, LCFSCycles.moveEvent, Function.comp_def, sub_eq_add_neg, add_comm]

theorem observed_restrict (arrival : Bool) (data : PSRawCycles.Base)
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (phase : ℝ) (a : ℤ) (n : ℕ) :
    ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
      (Ioc (clear data a - phase) (clear data (a + n) - phase)) =
        translate (clear data a - phase) (localInput (coordinate arrival) (blocks data a n)) := by
  rw [observed_phase]
  have hL : clear data a - phase = -phase + clear data a := by ring
  have hU : clear data (a + n) - phase = -phase + clear data (a + n) := by ring
  rw [hL, hU, restrict_translate, PSCycleProjection.observed_restrict arrival data hIdle,
    translate_comp]
end ButterflyQueues.PSCyclePhaseWindow