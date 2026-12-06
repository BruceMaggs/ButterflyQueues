module
public import ButterflyQueues.PSCycleStateReversal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSStationaryReversal
open PSCycleStateReversal

theorem base_idle_positive {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ data ∂PSRawCycles.baseLaw rate, ∀ i, 0 < (data.2 i : ℝ) := by
  have := PSRawBusy.law_probability hr hRate
  have := EquilibriumExponential.gapProcess_probability hr
  exact Measure.quasiMeasurePreserving_snd.ae (EquilibriumExponential.gaps_ae_positive hr)

theorem sample_reversed {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PSRawCycles.sampleLaw rate, Reversed (path pair) := by
  have := PSRawCycles.baseLaw_probability hr hRate
  have hRoof : Measurable PSRawCycles.roof := PSCycles.measurable_roof.comp PSRawCycles.measurable_record
  have hInterior := CycleReversal.measurableSet_interior PSRawCycles.roof hRoof
  have hGoodSample : ∀ᵐ pair ∂PSRawCycles.sampleLaw rate, Windows (path pair) :=
    (path_preserving hr hRate).quasiMeasurePreserving.ae (PSSourceAllWindows.path_windows hr hRate)
  have hFreqR : 0 < (PSCycles.frequency rate : ℝ) := by
    rw [PSCycles.frequency_coe hr hRate]
    exact mul_pos (by exact_mod_cast hr) (sub_pos.mpr hRate)
  have hFreq : (PSCycles.frequency rate : ENNReal) ≠ 0 := by
    exact_mod_cast (ne_of_gt (NNReal.coe_pos.mp hFreqR))
  change ∀ᵐ pair ∂(PSCycles.frequency rate : ENNReal) •
      (((PSRawCycles.baseLaw rate).prod (volume : Measure ℝ)).restrict
        (CycleReversal.interior PSRawCycles.roof)), Windows (path pair) at hGoodSample
  have hGoodRestr := (Measure.ae_ennreal_smul_measure_iff hFreq).mp hGoodSample
  have hGoodProduct := (ae_restrict_iff' hInterior).mp hGoodRestr
  have hGoodSections := Measure.ae_ae_of_ae_prod hGoodProduct
  have hSections : ∀ᵐ data ∂PSRawCycles.baseLaw rate, ∀ᵐ phase : ℝ ∂volume,
      (data, phase) ∈ CycleReversal.interior PSRawCycles.roof → Reversed (path (data, phase)) := by
    filter_upwards [PSRawCycles.base_regular hr hRate, base_idle_positive hr hRate, hGoodSections]
      with data hValid hIdle hGood
    have hv : ∀ i, PSBusyTraceValidity.Valid (PSRawBusy.record (data.1 i)) :=
      fun i => PSRawBusy.regular_valid (hValid i)
    filter_upwards [ae_phase data hv hIdle, hGood] with phase hRev hWindows
    intro hIn
    exact hRev (hWindows hIn)
  have hTarget : MeasurableSet {pair : PSRawCycles.Base × ℝ |
      pair ∈ CycleReversal.interior PSRawCycles.roof → Reversed (path pair)} := by
    have he : {pair : PSRawCycles.Base × ℝ |
        pair ∈ CycleReversal.interior PSRawCycles.roof → Reversed (path pair)} =
        (CycleReversal.interior PSRawCycles.roof)ᶜ ∪ path ⁻¹' {p | Reversed p} := by
      ext pair
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [he]
    exact hInterior.compl.union (measurableSet_reversed.preimage measurable_path)
  have hProduct := (Measure.ae_prod_iff_ae_ae hTarget).mpr hSections
  have hRestricted := (ae_restrict_iff' hInterior).mpr hProduct
  exact Measure.ae_smul_measure hRestricted _

theorem path_reversed {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ p ∂PSCycles.pathLaw rate, Reversed p := by
  have h : ∀ᵐ p ∂(PSRawCycles.sampleLaw rate).map path, Reversed p :=
    (ae_map_iff measurable_path.aemeasurable measurableSet_reversed).mpr (sample_reversed hr hRate)
  rwa [(path_preserving hr hRate).map_eq] at h

theorem state_reversed {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (fun p => PSJointQueue.pathState 0 (LCFSCycles.reversePath p)) =ᵐ[PSCycles.pathLaw rate]
      (fun p => PSRegularTrace.flip (PSJointQueue.pathState 0 p)) := by
  filter_upwards [path_reversed hr hRate] with p hp
  change PSRegularTrace.flip (PSJointQueue.pathState 0 (LCFSCycles.reversePath p)) = PSJointQueue.pathState 0 p at hp
  have h := congrArg PSRegularTrace.flip hp
  rw [PSRegularTrace.flip_involutive _] at h
  exact h
end ButterflyQueues.PSStationaryReversal