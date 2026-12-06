module
public import ButterflyQueues.PSTimedRecords
public import ButterflyQueues.PSTimedTraceSplit
public import ButterflyQueues.PSSourceAllWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSFiniteWindowReversal
open PSTimedRecords PSRegularTrace
open LCFSStackReversal (Action elapsed)

theorem reflected_input (T : NNReal) (μ : Measure ℝ) (hZero : μ {0} = 0) (hEnd : μ {(T : ℝ)} = 0) :
    PSSourcePastReplay.input T (PoissonDeparture.reflect μ) = LCFSFiniteReconstruction.windowInput T μ := by
  unfold PSSourcePastReplay.input PoissonDeparture.reflect LCFSFiniteReconstruction.windowInput
  rw [Measure.restrict_map measurable_neg measurableSet_Ioc,
    Measure.map_map (by fun_prop) measurable_neg]
  have hPre : (fun x : ℝ => -x) ⁻¹' Ioc (-(T : ℝ)) 0 = Ico 0 (T : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hPre, Measure.restrict_congr_set (Ico_ae_eq_Ioc' hZero hEnd)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem evolution_good {initial final : State} {actions : List Action}
    (ha : Evolution initial actions final) (hg : PSNormalization.Good initial) : PSNormalization.Good final := by
  induction ha with
  | nil => exact hg
  | cons step tail ih => exact ih (PSNormalization.Step_preserves step hg)

theorem finite_reversal (μ : Bool → Measure ℝ) (L U : ℝ) (actions : List Action)
    (ha : Evolution [] actions []) (hDuration : (elapsed actions : ℝ) = U - L)
    (hRecords : ∀ arrival : Bool, (μ arrival).restrict (Ioc L U) = recordMeasure arrival L actions)
    (hL : L < 0) (hU : 0 < U)
    (hCut : (-L).toNNReal ∉ PSTraceLocation.boundaries actions)
    (hDepEnd : μ false {U} = 0) (forward backward : State)
    (hForward : PSSourcePastReplay.state (-L).toNNReal (μ true) = forward)
    (hBackward : PSSourcePastReplay.state U.toNNReal (PoissonDeparture.reflect (μ false)) = backward) :
    flip backward = forward := by
  let S : NNReal := (-L).toNNReal
  have hS : (S : ℝ) = -L := Real.coe_toNNReal _ (by linarith)
  have hSpos : 0 < S := by apply NNReal.coe_pos.mp; rw [hS]; linarith
  have hSlt : S < elapsed actions := by apply NNReal.coe_lt_coe.mp; rw [hS, hDuration]; linarith
  have hClock : L + (S : ℝ) = 0 := by rw [hS]; ring
  obtain ⟨middle, first, last, hFirst, hLast, heFirst, heLast, hi, hTimed⟩ :=
    PSTimedTraceSplit.split_interior ha S hSpos hSlt hCut
  have hSum : S + elapsed last = elapsed actions := by rw [heLast, add_tsub_cancel_of_le hSlt.le]
  have hLastTime : (elapsed last : ℝ) = U := by
    have h := congrArg NNReal.toReal hSum
    rw [NNReal.coe_add, hS, hDuration] at h
    linarith
  have hNoLeft (arrival : Bool) : L ∉ selected arrival (LCFSTimedReversal.observe L actions) := by
    apply (singleton_zero_iff _ _).mp
    change recordMeasure arrival L actions {L} = 0
    rw [← hRecords arrival, Measure.restrict_apply (measurableSet_singleton _)]
    simp
  have hNoCurrent (arrival : Bool) : 0 ∉ selected arrival (LCFSTimedReversal.observe L actions) := by
    have h := no_selected_at_cut arrival L actions S hCut
    rwa [hClock] at h
  have hNoEnd : U ∉ selected false (LCFSTimedReversal.observe L actions) := by
    apply (singleton_zero_iff _ _).mp
    change recordMeasure false L actions {U} = 0
    rw [← hRecords false]
    exact (Measure.restrict_eq_self _ (by
      simp only [singleton_subset_iff, mem_Ioc]
      exact ⟨by linarith, le_rfl⟩)).trans hDepEnd
  have hPrefix : (recordMeasure true L actions).restrict (Ioc L 0) = recordMeasure true L first := by
    have h := trace_window true L actions [] actions first last 0 S
      (by intro c; simp [LCFSTimedReversal.observe]) hTimed rfl heFirst
      (by simpa using hNoLeft true) (by simpa only [NNReal.coe_zero, add_zero, hClock] using hNoCurrent true)
    simpa only [NNReal.coe_zero, add_zero, hClock] using h
  have hSuffix : (recordMeasure false L actions).restrict (Ioc 0 U) = recordMeasure false 0 last := by
    have h := trace_window false L actions first last last [] S (elapsed last) hTimed
      (by intro c; simp [LCFSTimedReversal.observe]) heFirst rfl
      (by simpa only [hClock] using hNoCurrent false)
      (by simpa only [hClock, zero_add, hLastTime] using hNoEnd)
    simpa only [hClock, zero_add, hLastTime] using h
  have hPrefixGlobal : (μ true).restrict (Ioc L 0) = recordMeasure true L first := by
    have hSub : Ioc L 0 ⊆ Ioc L U := fun x hx => ⟨hx.1, hx.2.trans hU.le⟩
    calc
      (μ true).restrict (Ioc L 0) = ((μ true).restrict (Ioc L U)).restrict (Ioc L 0) := by
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hSub]
      _ = _ := by rw [hRecords true, hPrefix]
  have hSuffixGlobal : (μ false).restrict (Ioc 0 U) = recordMeasure false 0 last := by
    have hSub : Ioc 0 U ⊆ Ioc L U := fun x hx => ⟨hL.trans hx.1, hx.2⟩
    calc
      (μ false).restrict (Ioc 0 U) = ((μ false).restrict (Ioc L U)).restrict (Ioc 0 U) := by
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hSub]
      _ = _ := by rw [hRecords false, hSuffix]
  have hInput : PSSourcePastReplay.input S (μ true) = PSCutReconstruction.input first := by
    unfold PSSourcePastReplay.input
    rw [hS, neg_neg, hPrefixGlobal]
    change (recordMeasure true L first).map (fun x => x + -L) = recordMeasure true 0 first
    simpa only [add_neg_cancel] using (recordMeasure_shift true L (-L) first).symm
  have hMidForward : middle = forward := by
    have hPhys : PSSourcePastReplay.state S (μ true) = middle := by
      unfold PSSourcePastReplay.state
      rw [hInput, ← heFirst]
      exact PSCutReconstruction.from_past hFirst hi
    exact hPhys.symm.trans hForward
  have hDepZero : μ false {0} = 0 := by
    have hSub : ({0} : Set ℝ) ⊆ Ioc L U := by simp [hL, hU.le]
    have hR := congrArg (fun ν : Measure ℝ => ν {0}) (hRecords false)
    rw [Measure.restrict_eq_self _ hSub] at hR
    exact hR.trans ((singleton_zero_iff _ _).mpr (hNoCurrent false))
  have hGood : PSNormalization.Good middle := evolution_good hFirst (by simp [PSNormalization.Good, UnitBound])
  have hWindow : PSFiniteReconstruction.windowState (elapsed last) (μ false) = middle :=
    PSFiniteReconstruction.window_state_of_completed_trace hLast hGood hi _ (by
      rw [hLastTime]
      exact hSuffixGlobal)
  have hLastNN : elapsed last = U.toNNReal := by
    apply NNReal.eq
    rw [hLastTime, Real.coe_toNNReal _ hU.le]
  rw [hLastNN] at hWindow
  have hInputReverse := reflected_input U.toNNReal (μ false) hDepZero
    (by simpa only [Real.coe_toNNReal _ hU.le] using hDepEnd)
  have hWindowReverse : PSFiniteReconstruction.windowState U.toNNReal (μ false) = flip backward := by
    unfold PSFiniteReconstruction.windowState
    rw [← hInputReverse]
    change flip (PSSourcePastReplay.state U.toNNReal (PoissonDeparture.reflect (μ false))) = flip backward
    rw [hBackward]
  exact hWindowReverse.symm.trans (hWindow.trans hMidForward)
end ButterflyQueues.PSFiniteWindowReversal