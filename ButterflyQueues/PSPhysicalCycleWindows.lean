module
public import ButterflyQueues.PSTimedRecords
public import ButterflyQueues.PSCyclePhaseWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSPhysicalCycleWindows
open PSTimedRecords PSCycleGeometry PSCycleWindow PSCycleProjection
open LCFSStackReversal (Action elapsed)

theorem recordMeasure_translate (arrival : Bool) (clock : ℝ) (actions : List Action) :
    recordMeasure arrival clock actions = translate clock (recordMeasure arrival 0 actions) := by
  have h := recordMeasure_shift arrival 0 clock actions
  simpa [translate, add_comm] using h

theorem localInput_coordinate (arrival : Bool) (bs : List PSWordComposition.Block) :
    localInput (coordinate arrival) bs = if arrival then PSWordComposition.arrivals bs else PSWordComposition.departures bs := by
  have hTrue : coordinate true = Prod.fst := by funext p; rfl
  have hFalse : coordinate false = Prod.snd := by funext p; rfl
  cases arrival <;> induction bs with
  | nil => rfl
  | cons b bs ih => simp_all [localInput, hTrue, hFalse, PSWordComposition.arrivals, PSWordComposition.departures]

theorem physical_window (data : PSRawCycles.Base)
    (hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)))
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (phase : ℝ) (a : ℤ) (n : ℕ) :
    ∃ actions : List Action, PSRegularTrace.Evolution [] actions [] ∧
      elapsed actions = PSWordComposition.duration (blocks data a n) ∧
      ∀ arrival : Bool,
        ((PSCycles.observe (PSRawCycles.record data, phase)).map (coordinate arrival)).restrict
          (Ioc (clear data a - phase) (clear data (a + n) - phase)) =
            recordMeasure arrival (clear data a - phase) actions := by
  obtain ⟨actions, ha, he, hi, hd⟩ := PSCycleWindow.physical hv a n
  refine ⟨actions, ha, he, ?_⟩
  intro arrival
  rw [PSCyclePhaseWindow.observed_restrict arrival data hIdle,
    localInput_coordinate, recordMeasure_translate]
  cases arrival with
  | false =>
      have hm := recordMeasure_nn false 0 actions
      simp only [NNReal.coe_zero, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      rw [hm, hd]
  | true =>
      have hm := recordMeasure_nn true 0 actions
      simp only [NNReal.coe_zero, ↓reduceIte] at hm ⊢
      rw [hm, hi]
end ButterflyQueues.PSPhysicalCycleWindows