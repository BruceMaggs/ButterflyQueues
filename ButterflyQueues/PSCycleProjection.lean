module
public import ButterflyQueues.CycleMeasureWindow
public import ButterflyQueues.PSPacketSupport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSCycleProjection
open PSCycleGeometry PSCycleWindow

def coordinate (arrival : Bool) (p : PSBusyTrace.Point) : ℝ := if arrival then p.1 else p.2

theorem measurable_coordinate (arrival : Bool) : Measurable (coordinate arrival) := by
  cases arrival <;> first | exact measurable_fst | exact measurable_snd

theorem raw_bounds (raw : PSRawBusy.Raw) :
    ∀ᵐ p ∂(PSRawBusy.record raw).2,
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ ((PSRawBusy.record raw).1 : ℝ) := by
  apply ae_iff.mpr
  exact PSPacketSupport.raw_supported raw

def cycle (arrival : Bool) (data : PSRawCycles.Base) (i : ℤ) : Measure ℝ :=
  (PSRawBusy.record (data.1 i)).2.map (fun p => start data i + coordinate arrival p)

theorem cycle_supported (arrival : Bool) (data : PSRawCycles.Base)
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (i : ℤ) :
    ∀ᵐ t ∂cycle arrival data i, t ∈ Ioc (clear data i) (clear data (i + 1)) := by
  apply (ae_map_iff (show Measurable (fun p => start data i + coordinate arrival p) from
    measurable_const.add (measurable_coordinate arrival)).aemeasurable measurableSet_Ioc).mpr
  filter_upwards [raw_bounds (data.1 i)] with p hp
  have hCoord : 0 ≤ coordinate arrival p ∧ coordinate arrival p ≤ (PSRawBusy.record (data.1 i)).1 := by
    cases arrival
    · exact ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
    · exact ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
  constructor
  · change clear data i < start data i + coordinate arrival p
    rw [clear]
    have h := hIdle (i - 1)
    linarith
  · change start data i + coordinate arrival p ≤ clear data (i + 1)
    rw [clear_succ]
    exact add_le_add le_rfl hCoord.2

theorem restrict_process (arrival : Bool) (data : PSRawCycles.Base)
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (a b : ℤ) :
    (Measure.sum (cycle arrival data)).restrict (Ioc (clear data a) (clear data b)) =
      ∑ i ∈ Finset.Ico a b, cycle arrival data i :=
  CycleMeasureWindow.restrict_cycles _ _ (clear_monotone data) (cycle_supported arrival data hIdle) a b

theorem observed_process (arrival : Bool) (data : PSRawCycles.Base) :
    (PSCycles.observe (PSRawCycles.record data, 0)).map (coordinate arrival) = Measure.sum (cycle arrival data) := by
  rw [PSCycles.observe, Measure.map_sum (measurable_coordinate arrival).aemeasurable]
  apply congrArg Measure.sum
  funext i
  letI : IsFiniteMeasure ((PSRawCycles.record data).1 i).2 := PSPacketSupport.raw_finite (data.1 i)
  rw [PSCycles.cycleMeasure, PSCycles.shift_eq_cut, LCFSTraceTransform.cut_eq,
    Measure.map_map (measurable_coordinate arrival) (by fun_prop)]
  change (PSRawBusy.record (data.1 i)).2.map
    ((coordinate arrival) ∘ (fun p : ℝ × ℝ => (p.1 + (start data i - 0), p.2 + (start data i - 0)))) = _
  cases arrival <;> simp [cycle, coordinate, Function.comp_def, add_comm]
theorem window_eq_sum (arrival : Bool) (data : PSRawCycles.Base) (a : ℤ) (n : ℕ) :
    window (coordinate arrival) data a n = ∑ i ∈ Finset.Ico a (a + n), cycle arrival data i := by
  induction n generalizing a with
  | zero => simp [window]
  | succ n ih =>
      have hSet : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
          insert a (Finset.Ico (a + 1) (a + ((n + 1 : ℕ) : ℤ))) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hNot : a ∉ Finset.Ico (a + 1) (a + ((n + 1 : ℕ) : ℤ)) := by simp
      rw [hSet, Finset.sum_insert hNot, window, ih]
      have he : a + 1 + (n : ℤ) = a + ((n + 1 : ℕ) : ℤ) := by omega
      rw [he]
      rfl

theorem observed_restrict (arrival : Bool) (data : PSRawCycles.Base)
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (a : ℤ) (n : ℕ) :
    ((PSCycles.observe (PSRawCycles.record data, 0)).map (coordinate arrival)).restrict
      (Ioc (clear data a) (clear data (a + n))) =
        translate (clear data a) (localInput (coordinate arrival) (blocks data a n)) := by
  rw [observed_process, restrict_process arrival data hIdle, ← window_eq_sum,
    translate_localInput _ (measurable_coordinate arrival)]
end ButterflyQueues.PSCycleProjection