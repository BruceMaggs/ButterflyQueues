module
public import ButterflyQueues.PSFinitePopulationBalance
public import ButterflyQueues.PSStationaryReversal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSCyclePopulationBalance
open PSCycleStateReversal PSCycleGeometry PSCycleWindow PSCycleProjection PSFlexibleWindows PSTimedRecords
open LCFSStackReversal (Action elapsed)

def Windows (time : ℝ) (p : Measure (ℝ × ℝ)) : Prop :=
  (∃ N : ℕ, ∀ left : ℝ, left ≤ - (N : ℝ) →
    PSFinitePopulationBalance.state left 0 (LCFSCycles.arrivalProcess p) = PSJointQueue.pathState 0 p) ∧
  (∃ N : ℕ, ∀ left : ℝ, left ≤ time - N →
    PSFinitePopulationBalance.state left time (LCFSCycles.arrivalProcess p) = PSJointQueue.pathState time p)

def Balance (time : ℝ) (p : Measure (ℝ × ℝ)) : Prop :=
  ((PSJointQueue.pathState 0 p).length : ENNReal) + LCFSCycles.arrivalProcess p (Ioc 0 time) =
    ((PSJointQueue.pathState time p).length : ENNReal) + LCFSCycles.departureProcess p (Ioc 0 time)

theorem measurableSet_balance (time : ℝ) : MeasurableSet {p | Balance time p} := by
  have hn (t : ℝ) : Measurable (fun p => ((PSJointQueue.pathState t p).length : ENNReal)) :=
    (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      (FiniteListSpace.measurable_length.comp (PSJointQueue.measurable_pathState t))
  exact measurableSet_eq_fun
    ((hn 0).add ((Measure.measurable_coe measurableSet_Ioc).comp LCFSCycles.measurable_arrivalProcess))
    ((hn time).add ((Measure.measurable_coe measurableSet_Ioc).comp LCFSCycles.measurable_departureProcess))

theorem path_windows {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) :
    ∀ᵐ p ∂PSCycles.pathLaw rate, Windows time p := by
  filter_upwards [PSSourceAtWindows.path_windows hr hRate 0,
    PSSourceAtWindows.path_windows hr hRate time] with p h0 ht
  exact ⟨by simpa only [PSFinitePopulationBalance.state, zero_sub] using h0, ht⟩

theorem phase_balance (data : PSRawCycles.Base)
    (word : ℤ → ℕ → List Action) (hw : ∀ a n, Witness data a n (word a n))
    (phase time : ℝ) (hTime : 0 < time)
    (hAvoid : ∀ (side : Bool) a n t, t ∈ PSTraceLocation.boundaries (word a n) →
      phase ≠ clear data a + (t : ℝ) - (if side then time else 0))
    (hWindows : Windows time (path (data, phase))) : Balance time (path (data, phase)) := by
  obtain ⟨⟨N0, h0⟩, ⟨NT, ht⟩⟩ := hWindows
  obtain ⟨q, hq⟩ := ((start_neg_tendsto data).eventually
    (eventually_lt_atBot (phase - (N0 : ℝ) - (NT : ℝ) - 1))).exists
  obtain ⟨k, hk⟩ := ((start_tendsto data).eventually
    (eventually_gt_atTop (phase + time + 1))).exists
  let a : ℤ := -(q : ℤ)
  let b : ℤ := (k : ℤ) + 1
  let n : ℕ := (b - a).toNat
  have hIndex : a + (n : ℤ) = b := by dsimp [a, b, n]; omega
  have hBefore : clear data a < phase - (N0 : ℝ) - (NT : ℝ) - 1 := by
    apply lt_of_le_of_lt _ hq
    unfold clear
    have := (data.2 (a - 1)).coe_nonneg
    linarith
  have hStartIdle : start data k ≤ idleCut data b := by
    change start data k ≤ idleCut data ((k : ℤ) + 1)
    rw [idleCut, clear_succ]
    have := Nat.cast_nonneg (α := ℝ) (PSRawBusy.record (data.1 k)).1
    have := (data.2 (((k : ℤ) + 1) - 1)).coe_nonneg
    linarith
  have hAfter : phase + time + 1 < idleCut data b := hk.trans_le hStartIdle
  let L := clear data a - phase
  let U := idleCut data b - phase
  have hL : L < 0 := by dsimp [L]; have := Nat.cast_nonneg (α := ℝ) N0; have := Nat.cast_nonneg (α := ℝ) NT; linarith
  have hU : time < U := by dsimp [U]; linarith
  have hCut (side : Bool) : (-(L) + (if side then time else 0)).toNNReal ∉ PSTraceLocation.boundaries (word a n) := by
    intro hc
    have hPos : 0 ≤ -L + (if side then time else 0) := by cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
    apply hAvoid side a n _ hc
    rw [Real.coe_toNNReal _ hPos]
    dsimp [L]
    ring
  let μ : Bool → Measure ℝ := fun side => (path (data, phase)).map (coordinate side)
  have hPhys := hw a n
  have hDuration : (elapsed (word a n) : ℝ) = U - L := by
    rw [hPhys.2.1, hIndex]
    dsimp [L, U]
    ring
  have hRecords (side : Bool) : (μ side).restrict (Ioc L U) = recordMeasure side L (word a n) := by
    simpa only [hIndex] using shifted_witness hPhys phase side
  have hBound0 : L ≤ -(N0 : ℝ) := by dsimp [L]; have := Nat.cast_nonneg (α := ℝ) NT; linarith
  have hBoundT : L ≤ time - (NT : ℝ) := by dsimp [L]; have := Nat.cast_nonneg (α := ℝ) N0; linarith
  have hForward0 := h0 L hBound0
  have hForwardT := ht L hBoundT
  have hc0 : (-L).toNNReal ∉ PSTraceLocation.boundaries (word a n) := by simpa using hCut false
  have hcT : (time - L).toNNReal ∉ PSTraceLocation.boundaries (word a n) := by simpa only [ite_true, sub_eq_add_neg, add_comm] using hCut true
  have hb := PSFinitePopulationBalance.window_balance μ L U time (word a n)
    hPhys.1 hDuration hRecords hL hTime hU hc0 hcT
  change PSFinitePopulationBalance.state L 0 (μ true) = _ at hForward0
  change PSFinitePopulationBalance.state L time (μ true) = _ at hForwardT
  rw [hForward0, hForwardT] at hb
  exact hb

theorem ae_phase (data : PSRawCycles.Base)
    (hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)))
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (time : ℝ) (hTime : 0 < time) :
    ∀ᵐ phase : ℝ ∂volume, Windows time (path (data, phase)) → Balance time (path (data, phase)) := by
  choose word hw using (fun (a : ℤ) (n : ℕ) => exists_witness data hv hIdle a n)
  have hAvoid (side : Bool) (a : ℤ) (n : ℕ) : ∀ᵐ phase : ℝ ∂volume,
      ∀ t ∈ PSTraceLocation.boundaries (word a n),
        phase ≠ clear data a + (t : ℝ) - (if side then time else 0) := by
    have h := (((PSTraceLocation.boundaries (word a n)).map
      (fun t : NNReal => clear data a + (t : ℝ) - (if side then time else 0))).toFinset.finite_toSet).countable.ae_notMem
        (volume : Measure ℝ)
    filter_upwards [h] with phase hp
    intro t ht he
    apply hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, he.symm⟩)
  have hAll : ∀ᵐ phase : ℝ ∂volume, ∀ (side : Bool) a n t,
      t ∈ PSTraceLocation.boundaries (word a n) →
        phase ≠ clear data a + (t : ℝ) - (if side then time else 0) :=
    ae_all_iff.mpr (fun side => ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun n => hAvoid side a n)))
  filter_upwards [hAll] with phase hp
  exact phase_balance data word hw phase time hTime hp
theorem sample_balance {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) (hTime : 0 < time) :
    ∀ᵐ pair ∂PSRawCycles.sampleLaw rate, Balance time (path pair) := by
  have := PSRawCycles.baseLaw_probability hr hRate
  have hRoof : Measurable PSRawCycles.roof := PSCycles.measurable_roof.comp PSRawCycles.measurable_record
  have hInterior := CycleReversal.measurableSet_interior PSRawCycles.roof hRoof
  have hGoodSample : ∀ᵐ pair ∂PSRawCycles.sampleLaw rate, Windows time (path pair) :=
    (path_preserving hr hRate).quasiMeasurePreserving.ae (path_windows hr hRate time)
  have hFreqR : 0 < (PSCycles.frequency rate : ℝ) := by
    rw [PSCycles.frequency_coe hr hRate]
    exact mul_pos (by exact_mod_cast hr) (sub_pos.mpr hRate)
  have hFreq : (PSCycles.frequency rate : ENNReal) ≠ 0 := by
    exact_mod_cast (ne_of_gt (NNReal.coe_pos.mp hFreqR))
  change ∀ᵐ pair ∂(PSCycles.frequency rate : ENNReal) •
      (((PSRawCycles.baseLaw rate).prod (volume : Measure ℝ)).restrict
        (CycleReversal.interior PSRawCycles.roof)), Windows time (path pair) at hGoodSample
  have hGoodRestr := (Measure.ae_ennreal_smul_measure_iff hFreq).mp hGoodSample
  have hGoodProduct := (ae_restrict_iff' hInterior).mp hGoodRestr
  have hGoodSections := Measure.ae_ae_of_ae_prod hGoodProduct
  have hSections : ∀ᵐ data ∂PSRawCycles.baseLaw rate, ∀ᵐ phase : ℝ ∂volume,
      (data, phase) ∈ CycleReversal.interior PSRawCycles.roof → Balance time (path (data, phase)) := by
    filter_upwards [PSRawCycles.base_regular hr hRate, PSStationaryReversal.base_idle_positive hr hRate, hGoodSections]
      with data hValid hIdle hGood
    have hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)) :=
      fun i => PSRawBusy.regular_valid (hValid i)
    filter_upwards [ae_phase data hv hIdle time hTime, hGood] with phase hRev hWindows
    intro hIn
    exact hRev (hWindows hIn)
  have hTarget : MeasurableSet {pair : PSRawCycles.Base × ℝ |
      pair ∈ CycleReversal.interior PSRawCycles.roof → Balance time (path pair)} := by
    have he : {pair : PSRawCycles.Base × ℝ |
        pair ∈ CycleReversal.interior PSRawCycles.roof → Balance time (path pair)} =
        (CycleReversal.interior PSRawCycles.roof)ᶜ ∪ path ⁻¹' {p | Balance time p} := by
      ext pair
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [he]
    exact hInterior.compl.union ((measurableSet_balance time).preimage measurable_path)
  have hProduct := (Measure.ae_prod_iff_ae_ae hTarget).mpr hSections
  have hRestricted := (ae_restrict_iff' hInterior).mpr hProduct
  exact Measure.ae_smul_measure hRestricted _

theorem path_balance {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) (hTime : 0 < time) :
    ∀ᵐ p ∂PSCycles.pathLaw rate, Balance time p := by
  have h : ∀ᵐ p ∂(PSRawCycles.sampleLaw rate).map path, Balance time p :=
    (ae_map_iff measurable_path.aemeasurable (measurableSet_balance time)).mpr (sample_balance hr hRate time hTime)
  rwa [(path_preserving hr hRate).map_eq] at h

end ButterflyQueues.PSCyclePopulationBalance
