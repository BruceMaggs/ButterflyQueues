module
public import ButterflyQueues.PSRawBusy
public import ButterflyQueues.PSCycles
public import ButterflyQueues.CycleLawTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSRawCycles
abbrev Base := (ℤ → PSRawBusy.Raw) × (ℤ → NNReal)
def record (data : Base) : PSCycles.Base := ((fun i => PSRawBusy.record (data.1 i)), data.2)
theorem measurable_record : Measurable record :=
  (measurable_pi_iff.mpr (fun i => PSRawBusy.measurable_record.comp
    ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd

def baseLaw (rate : NNReal) : Measure Base :=
  (Measure.infinitePi (fun _ : ℤ => PSRawBusy.law rate)).prod
    (EquilibriumExponential.gapProcessLaw rate)

theorem baseLaw_probability {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (baseLaw rate) := by
  have := PSRawBusy.law_probability hr hRate
  have := EquilibriumExponential.gapProcess_probability hr
  unfold baseLaw
  infer_instance

theorem record_base_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving record (baseLaw rate) (PSCycles.baseLaw rate) := by
  have := PSRawBusy.law_probability hr hRate
  have := PSBusyTrace.law_probability hr hRate
  have := EquilibriumExponential.gapProcess_probability hr
  refine ⟨measurable_record, ?_⟩
  change (((Measure.infinitePi (fun _ : ℤ => PSRawBusy.law rate)).prod _).map
    (Prod.map (fun a : ℤ → PSRawBusy.Raw => fun i => PSRawBusy.record (a i)) id)) = _
  have hm : Measurable (fun a : ℤ → PSRawBusy.Raw => fun i => PSRawBusy.record (a i)) :=
    measurable_pi_iff.mpr (fun i => PSRawBusy.measurable_record.comp (measurable_pi_apply i))
  rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id,
    Measure.infinitePi_map_pi _ (fun _ => PSRawBusy.measurable_record)]
  simp_rw [PSRawBusy.record_law]
  rfl

def roof (data : Base) : ℝ := PSCycles.roof (record data)
def sampleLaw (rate : NNReal) : Measure (Base × ℝ) :=
  CycleReversal.law (baseLaw rate) roof (PSCycles.frequency rate)

theorem record_sample_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving (CycleLawTransport.changeBase record) (sampleLaw rate) (PSCycles.sampleLaw rate) := by
  have := baseLaw_probability hr hRate
  have := PSCycles.baseLaw_probability hr hRate
  exact CycleLawTransport.law_preserving _ _ record (record_base_law hr hRate)
    roof PSCycles.roof PSCycles.measurable_roof (fun _ => rfl) _
theorem base_regular {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ data ∂baseLaw rate, ∀ i, data.1 i ∈ PSRawBusy.regular := by
  have := PSRawBusy.law_probability hr hRate
  have := EquilibriumExponential.gapProcess_probability hr
  have hEach (i : ℤ) : ∀ᵐ a ∂Measure.infinitePi (fun _ : ℤ => PSRawBusy.law rate),
      a i ∈ PSRawBusy.regular :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => PSRawBusy.law rate) i).quasiMeasurePreserving.ae
      (PSRawBusy.law_regular rate)
  have hAll : ∀ᵐ a ∂Measure.infinitePi (fun _ : ℤ => PSRawBusy.law rate),
      ∀ i, a i ∈ PSRawBusy.regular := (ae_all_iff).mpr hEach
  exact Measure.quasiMeasurePreserving_fst.ae hAll

theorem sample_regular {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂sampleLaw rate, ∀ i, pair.1.1 i ∈ PSRawBusy.regular := by
  have := baseLaw_probability hr hRate
  have hProduct : ∀ᵐ pair ∂(baseLaw rate).prod (volume : Measure ℝ),
      ∀ i, pair.1.1 i ∈ PSRawBusy.regular :=
    Measure.quasiMeasurePreserving_fst.ae (base_regular hr hRate)
  exact Measure.ae_smul_measure (ae_restrict_of_ae hProduct) _

theorem sample_valid {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂sampleLaw rate, ∀ i, PSBusyTraceValidity.Valid ((record pair.1).1 i) := by
  filter_upwards [sample_regular hr hRate] with pair hp
  exact fun i => PSRawBusy.regular_valid (hp i)
end ButterflyQueues.PSRawCycles