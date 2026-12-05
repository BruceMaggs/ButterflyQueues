module
public import ButterflyQueues.LCFSBusyMean

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSCycleSampling
open CycleStationarity

section ChangeCut
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem window_base_variable (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E)
    (hState : Measurable state) (shift : Ω → Ω) (hShift : MeasurePreserving shift μ μ)
    (lower upper : Ω → ℝ) (hLower : Measurable lower) (hUpper : Measurable upper) :
    window μ (fun pair => state (shift pair.1, pair.2)) (lower ∘ shift) (upper ∘ shift) =
      window μ state lower upper := by
  have hMap := hShift.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hSet : Prod.map shift id ⁻¹' strip lower upper = strip (lower ∘ shift) (upper ∘ shift) := rfl
  have hRestricted := hMap.restrict_preimage (measurableSet_strip hLower hUpper)
  rw [hSet] at hRestricted
  have h := congrArg (fun measure : Measure (Ω × ℝ) => measure.map state) hRestricted.map_eq
  rw [Measure.map_map hState hMap.measurable] at h
  exact h

/-- Move each cycle cut forward inside its own cycle. The missing end
piece is exactly the next cycle's missing beginning piece, by base shift
invariance. This is equality of occupation measures, not a stationarity
assumption about a newly constructed process. -/
theorem window_change_cut (μ : Measure Ω) [SFinite μ] (state : Ω × ℝ → E)
    (hState : Measurable state) (roof offset : Ω → ℝ) (hRoof : Measurable roof)
    (hOffset : Measurable offset) (shift : Ω → Ω) (hShift : MeasurePreserving shift μ μ)
    (hCycle : ∀ ω t, state (ω, t + roof ω) = state (shift ω, t))
    (hNonneg : ∀ ω, 0 ≤ offset ω) (hBound : ∀ ω, offset ω ≤ roof ω) :
    window μ (fun pair => state (pair.1, pair.2 + offset pair.1)) (fun _ => 0)
      (fun ω => roof ω + offset (shift ω) - offset ω) =
      window μ state (fun _ => 0) roof := by
  have hNextMeas : Measurable (fun ω => offset (shift ω)) := hOffset.comp hShift.measurable
  have hEndMeas : Measurable (fun ω => roof ω + offset (shift ω)) := hRoof.add hNextMeas
  have hBoundary : window μ state roof (fun ω => roof ω + offset (shift ω)) =
      window μ state (fun _ => 0) offset := by
    have hRephase := window_rephase μ state hState (fun _ => 0)
      (fun ω => offset (shift ω)) roof measurable_const hNextMeas hRoof
    have hFun : (fun pair : Ω × ℝ => state (pair.1, pair.2 + roof pair.1)) =
        fun pair => state (shift pair.1, pair.2) := funext (fun pair => hCycle pair.1 pair.2)
    rw [hFun] at hRephase
    have hStart : (fun ω : Ω => (0 : ℝ) + roof ω) = roof := by funext ω; ring
    have hEnd : (fun ω => offset (shift ω) + roof ω) = fun ω => roof ω + offset (shift ω) := by
      funext ω; ring
    rw [hStart, hEnd] at hRephase
    rw [← hRephase]
    exact window_base_variable μ state hState shift hShift (fun _ => 0) offset measurable_const hOffset
  have hOld := window_add_adjacent μ state hState (fun _ => 0) offset roof hOffset hRoof hNonneg hBound
  have hNew := window_add_adjacent μ state hState offset roof
    (fun ω => roof ω + offset (shift ω)) hRoof hEndMeas hBound
    (fun ω => le_add_of_nonneg_right (hNonneg (shift ω)))
  have hRephase := window_rephase μ state hState (fun _ => 0)
    (fun ω => roof ω + offset (shift ω) - offset ω) offset measurable_const
    (hEndMeas.sub hOffset) hOffset
  have hStart : (fun ω : Ω => (0 : ℝ) + offset ω) = offset := by funext ω; ring
  have hEnd : (fun ω => roof ω + offset (shift ω) - offset ω + offset ω) =
      fun ω => roof ω + offset (shift ω) := by funext ω; ring
  rw [hStart, hEnd] at hRephase
  rw [hRephase, ← hNew, hBoundary, add_comm, hOld]

end ChangeCut

open LCFSCycles

def offset (data : Base) : ℝ := (data.2 (-1) : ℝ) / 2
def busyRoof (data : Base) : ℝ := ((data.1 0).1 : ℝ) + (data.2 0 : ℝ)
def busyObserve (pair : Base × ℝ) : Measure Event := observe (pair.1, pair.2 + offset pair.1)

theorem measurable_offset : Measurable offset := by
  have hIdle : Measurable (fun data : Base => (data.2 (-1) : ℝ)) :=
    measurable_coe_nnreal_real.comp ((measurable_pi_apply (-1 : ℤ)).comp measurable_snd)
  exact hIdle.div_const 2

theorem roof_coboundary (data : Base) : roof data + offset (shiftBase data) - offset data = busyRoof data := by
  simp only [roof, gaps, offset, shiftBase, busyRoof, zero_sub, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_natCast]
  norm_num
  ring

/-- Sampling at a busy-period beginning, with a whole busy+idle cycle,
gives exactly the marked-path law previously cut at idle midpoints. -/
theorem pathLaw_from_busy_start {rate : ℝ≥0} (hr : 0 < rate) :
    pathLaw rate = CycleStationarity.law (baseLaw rate) busyObserve busyRoof (frequency rate) := by
  have := baseLaw_probability hr
  unfold pathLaw sampleLaw
  rw [CycleReversal.observable_law_eq_cycle _ _ measurable_roof _ _ measurable_observe]
  unfold CycleStationarity.law
  congr 1
  symm
  have hWindow := window_change_cut (baseLaw rate) observe measurable_observe roof offset
    measurable_roof measurable_offset shiftBase (shiftBase_preserving hr) observe_cycle
    (fun data => div_nonneg (NNReal.coe_nonneg _) (by norm_num)) ?_
  · simp_rw [roof_coboundary] at hWindow
    exact hWindow
  · intro data
    change (data.2 (-1) : ℝ) / 2 ≤ ((data.2 (0 - 1) + data.2 0) / 2 : ℝ≥0) + ((data.1 0).1 : ℝ)
    simp only [zero_sub, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
    have hIdle : (0 : ℝ) ≤ data.2 0 := NNReal.coe_nonneg _
    have hBusy : (0 : ℝ) ≤ (data.1 0).1 := Nat.cast_nonneg _
    linarith

theorem busyStart_zero (data : Base) : busyStart data 0 = offset data := by
  simp only [busyStart, BilateralRenewal.anchor_zero, offset, zero_sub, zero_add]

theorem busy_cycleRecords_zero (data : Base) (t : ℝ) :
    cycleRecords (data, t + offset data) 0 = (data.1 0).2.map (shiftEvent (-t)) := by
  unfold cycleRecords
  rw [busyStart_zero]
  congr 2
  ring

/-- Explicit stationary sampling from a typical iid busy+idle cycle:
length bias is occupation over its entire duration, normalized by the
proved busy-period start intensity. -/
theorem pathLaw_from_busy_start_explicit {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    pathLaw rate = CycleStationarity.law (baseLaw rate) busyObserve busyRoof
      (Real.toNNReal ((rate : ℝ) * (1 - (rate : ℝ)))) := by
  rw [pathLaw_from_busy_start hr]
  have hFrequency : frequency rate = Real.toNNReal ((rate : ℝ) * (1 - (rate : ℝ))) := by
    apply NNReal.eq
    rw [LCFSBusyMean.frequency_coe hr hRate, Real.coe_toNNReal _
      (mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr hRate.le))]
  rw [hFrequency]

end ButterflyQueues.LCFSCycleSampling
