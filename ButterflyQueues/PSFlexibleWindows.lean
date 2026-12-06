module
public import ButterflyQueues.PSPhysicalCycleWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSFlexibleWindows
open PSCycleGeometry PSCycleWindow PSCycleProjection PSTimedRecords
open LCFSStackReversal (Action elapsed)

theorem cycle_bounds (arrival : Bool) (data : PSRawCycles.Base) (i : ℤ) :
    ∀ᵐ t ∂cycle arrival data i, start data i ≤ t ∧ t ≤ clear data (i + 1) := by
  apply (ae_map_iff (show Measurable (fun p => start data i + coordinate arrival p) from
    measurable_const.add (measurable_coordinate arrival)).aemeasurable
      ((measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))).mpr
  filter_upwards [raw_bounds (data.1 i)] with p hp
  have hc : 0 ≤ coordinate arrival p ∧ coordinate arrival p ≤ (PSRawBusy.record (data.1 i)).1 := by
    cases arrival
    · exact ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
    · exact ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
  change start data i ≤ start data i + coordinate arrival p ∧
    start data i + coordinate arrival p ≤ clear data (i + 1)
  rw [clear_succ]
  constructor <;> linarith [hc.1, hc.2]

theorem restrict_flexible (arrival : Bool) (data : PSRawCycles.Base) (a b : ℤ) (left right : ℝ)
    (hL : clear data a ≤ left) (hLS : left < start data a)
    (hR : clear data b ≤ right) (hRS : right < start data b) :
    (Measure.sum (cycle arrival data)).restrict (Ioc left right) = ∑ i ∈ Finset.Ico a b, cycle arrival data i := by
  apply CycleMeasureWindow.restrict_finite _ _ measurableSet_Ioc
  · intro i hi
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [cycle_bounds arrival data i] with t ht
    exact ⟨hLS.trans_le ((start_monotone data hai).trans ht.1),
      ht.2.trans ((clear_monotone data (by omega)).trans hR)⟩
  · intro i hi
    apply Measure.restrict_eq_zero.mpr
    have hAvoid : ∀ᵐ t ∂cycle arrival data i, t ∉ Ioc left right := by
      filter_upwards [cycle_bounds arrival data i] with t ht
      intro hMem
      have hCases : i < a ∨ b ≤ i := by simpa only [Finset.mem_Ico, not_and_or, not_le, not_lt] using hi
      rcases hCases with hia | hbi
      · have h := ht.2.trans ((clear_monotone data (show i + 1 ≤ a by omega)).trans hL)
        exact (not_lt_of_ge h) hMem.1
      · have h := hRS.trans_le ((start_monotone data hbi).trans ht.1)
        exact (not_lt_of_ge hMem.2) h
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hAvoid

theorem observed_flexible (arrival : Bool) (data : PSRawCycles.Base) (phase : ℝ)
    (a b : ℤ) (left right : ℝ)
    (hL : clear data a ≤ left) (hLS : left < start data a)
    (hR : clear data b ≤ right) (hRS : right < start data b) :
    ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
      (Ioc (left - phase) (right - phase)) =
        translate (-phase) (∑ i ∈ Finset.Ico a b, cycle arrival data i) := by
  rw [PSCyclePhaseWindow.observed_phase]
  have hleft : left - phase = -phase + left := by ring
  have hright : right - phase = -phase + right := by ring
  rw [hleft, hright, PSCyclePhaseWindow.restrict_translate, observed_process,
    restrict_flexible arrival data a b left right hL hLS hR hRS]

def idleCut (data : PSRawCycles.Base) (i : ℤ) : ℝ := clear data i + (data.2 (i - 1) : ℝ) / 2

theorem clear_lt_start (data : PSRawCycles.Base) (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (i : ℤ) :
    clear data i < start data i := by
  rw [clear]
  linarith [hIdle (i - 1)]

theorem idleCut_between (data : PSRawCycles.Base) (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (i : ℤ) :
    clear data i < idleCut data i ∧ idleCut data i < start data i := by
  have h := hIdle (i - 1)
  unfold idleCut clear
  constructor <;> linarith

theorem extend_window (arrival : Bool) (data : PSRawCycles.Base) (hIdle : ∀ i, 0 < (data.2 i : ℝ))
    (phase : ℝ) (a b : ℤ) :
    ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
      (Ioc (clear data a - phase) (idleCut data b - phase)) =
    ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
      (Ioc (clear data a - phase) (clear data b - phase)) := by
  rw [observed_flexible arrival data phase a b _ _ le_rfl (clear_lt_start data hIdle a)
      (idleCut_between data hIdle b).1.le (idleCut_between data hIdle b).2,
    observed_flexible arrival data phase a b _ _ le_rfl (clear_lt_start data hIdle a)
      le_rfl (clear_lt_start data hIdle b)]
theorem physical_window (data : PSRawCycles.Base)
    (hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)))
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (phase : ℝ) (a : ℤ) (n : ℕ) :
    ∃ actions : List Action, PSRegularTrace.Evolution [] actions [] ∧
      (elapsed actions : ℝ) = idleCut data (a + n) - clear data a ∧
      ∀ arrival : Bool,
        ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
          (Ioc (clear data a - phase) (idleCut data (a + n) - phase)) =
            recordMeasure arrival (clear data a - phase) actions := by
  obtain ⟨actions, ha, he, hRecords⟩ := PSPhysicalCycleWindows.physical_window data hv hIdle phase a n
  let gap : NNReal := data.2 (a + (n : ℤ) - 1) / 2
  have hIdleTrace : PSRegularTrace.Evolution [] [.service gap] [] :=
    PSRegularTrace.Evolution.cons (PSRegularTrace.Step.service (PSRegularTrace.Flow.idle gap))
      (PSRegularTrace.Evolution.nil _)
  refine ⟨actions ++ [.service gap], ha.append hIdleTrace, ?_, ?_⟩
  · simp only [LCFSStackReversal.elapsed_append, LCFSStackReversal.elapsed_cons,
      LCFSStackReversal.Action.duration, LCFSStackReversal.elapsed_nil, add_zero, NNReal.coe_add, he]
    rw [PSCycleWindow.duration]
    simp only [gap, NNReal.coe_div, NNReal.coe_ofNat, idleCut]
    ring
  · intro arrival
    rw [extend_window arrival data hIdle phase a (a + n)]
    have hNoEvents : recordMeasure arrival (clear data a - phase) (actions ++ [.service gap]) =
        recordMeasure arrival (clear data a - phase) actions := by
      simp [recordMeasure, LCFSTimedReversal.observe_append, LCFSTimedReversal.observe,
        LCFSTimedReversal.emissions]
    rw [hNoEvents]
    exact hRecords arrival

theorem no_atom_idle (arrival : Bool) (data : PSRawCycles.Base) (i : ℤ) (t : ℝ)
    (ht : clear data i < t) (hs : t < start data i) :
    ((PSCycles.observe (PSRawCycles.record data, 0)).map (coordinate arrival)) {t} = 0 := by
  rw [observed_process, Measure.sum_apply _ (measurableSet_singleton _)]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  have hAvoid : ∀ᵐ x ∂cycle arrival data j, x ≠ t := by
    filter_upwards [cycle_bounds arrival data j] with x hx
    intro he
    subst x
    by_cases hj : j < i
    · have h := hx.2.trans (clear_monotone data (show j + 1 ≤ i by omega))
      exact (not_lt_of_ge h) ht
    · have h := (start_monotone data (show i ≤ j by omega)).trans hx.1
      exact (not_lt_of_ge h) hs
  simpa using ae_iff.mp hAvoid

theorem no_atom_idle_phase (arrival : Bool) (data : PSRawCycles.Base) (phase : ℝ) (i : ℤ)
    (t : ℝ) (ht : clear data i < t) (hs : t < start data i) :
    ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)) {t - phase} = 0 := by
  rw [PSCyclePhaseWindow.observed_phase, translate,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have he : (fun x : ℝ => -phase + x) ⁻¹' {t - phase} = {t} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [he]
  exact no_atom_idle arrival data i t ht hs
end ButterflyQueues.PSFlexibleWindows