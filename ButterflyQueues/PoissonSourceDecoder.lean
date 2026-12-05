module
public import ButterflyQueues.OrderedPointRecovery
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonSourceDecoder
open BilateralRenewal
abbrev Sample := Gaps × ℝ

def Good (pair : Sample) : Prop :=
  (∀ i, 0 < (pair.1 i : ℝ)) ∧ (0 < pair.2 ∧ pair.2 ≤ roof pair.1) ∧
    EquilibriumExponential.LocallyFinite (state pair)

theorem measurableSet_good : MeasurableSet {pair | Good pair} := by
  have hp : MeasurableSet {pair : Sample | ∀ i, 0 < (pair.1 i : ℝ)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const
      (measurable_coe_nnreal_real.comp ((measurable_pi_apply i).comp measurable_fst)))
  exact hp.inter (((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_roof.comp measurable_fst))).inter
      (EquilibriumExponential.measurableSet_locallyFinite.preimage measurable_state))

abbrev RegularSample := {pair : Sample // Good pair}
instance : StandardBorelSpace RegularSample := measurableSet_good.standardBorel

def encode (pair : RegularSample) : (ℚ × ℚ) → ℝ≥0∞ :=
  RealRationalCounts.encode (state pair.val)

theorem measurable_encode : Measurable encode :=
  RealRationalCounts.measurable_encode.comp (measurable_state.comp measurable_subtypeVal)

theorem encode_injective : Function.Injective encode := by
  intro a b h
  apply Subtype.ext
  exact OrderedPointRecovery.gaps_phase_eq a.property.1 b.property.1
    a.property.2.1 b.property.2.1
    (OrderedPointRecovery.eq_of_locallyFinite_encode_eq _ _ a.property.2.2 h)

theorem embedding : MeasurableEmbedding encode := measurable_encode.measurableEmbedding encode_injective

theorem ae_good {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, Good pair := by
  have hp := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.gaps_ae_positive hr)
  have hpScaled := Measure.ae_smul_measure (ae_restrict_of_ae hp
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  have hBand := Measure.ae_smul_measure
    (ae_restrict_mem (μ := (EquilibriumExponential.gapProcessLaw rate).prod (volume : Measure ℝ)) (CycleStationarity.measurableSet_strip
      (lower := fun _ => 0) measurable_const measurable_roof)) (rate : ℝ≥0∞)
  have hPres : MeasurePreserving state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  filter_upwards [hpScaled, hBand,
    hPres.quasiMeasurePreserving.ae (EquilibriumExponential.sourceLaw_ae_locallyFinite hr)] with pair hp hb hl
  exact ⟨hp, hb, hl⟩

instance : Nonempty RegularSample := by
  have hr : (0 : ℝ≥0) < 1 := zero_lt_one
  have := PoissonOriginCalibration.samplingLaw_probability hr
  obtain ⟨pair, hp⟩ := (ae_good hr).exists
  exact ⟨⟨pair, hp⟩⟩

/-- A measurable recovery of the original stationary exponential gap and
phase sample from the external Poisson point measure alone. -/
def decode (μ : Measure ℝ) : Sample :=
  (embedding.invFun (RealRationalCounts.encode μ)).val

theorem measurable_decode : Measurable decode :=
  measurable_subtypeVal.comp (embedding.measurable_invFun.comp RealRationalCounts.measurable_encode)

theorem decode_state (pair : Sample) (hp : Good pair) : decode (state pair) = pair := by
  have h := embedding.leftInverse_invFun ⟨pair, hp⟩
  exact congrArg Subtype.val h

theorem decode_state_ae {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, decode (state pair) = pair :=
  (ae_good hr).mono (fun pair hp => decode_state pair hp)

theorem decode_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving decode (EquilibriumExponential.sourceLaw rate)
      (PoissonOriginCalibration.samplingLaw rate) := by
  refine ⟨measurable_decode, ?_⟩
  rw [← PoissonOriginCalibration.samplingLaw_map_state hr,
    Measure.map_map measurable_decode measurable_state]
  calc
    _ = (PoissonOriginCalibration.samplingLaw rate).map id :=
      Measure.map_congr (decode_state_ae hr)
    _ = _ := Measure.map_id

theorem source_encode_mem_range {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      RealRationalCounts.encode μ ∈ Set.range encode := by
  rw [← PoissonOriginCalibration.samplingLaw_map_state hr]
  apply (ae_map_iff measurable_state.aemeasurable
    (embedding.measurableSet_range.preimage RealRationalCounts.measurable_encode)).mpr
  filter_upwards [ae_good hr] with pair hp
  exact ⟨⟨pair, hp⟩, rfl⟩

theorem state_decode {μ : Measure ℝ}
    (hμ : RealRationalCounts.encode μ ∈ Set.range encode) : state (decode μ) = μ := by
  obtain ⟨pair, hPair⟩ := hμ
  have hDecode : decode μ = pair.val := by
    unfold decode
    rw [← hPair]
    exact congrArg Subtype.val (embedding.leftInverse_invFun pair)
  rw [hDecode]
  exact OrderedPointRecovery.eq_of_locallyFinite_encode_eq _ _ pair.property.2.2 hPair

theorem state_decode_ae {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, state (decode μ) = μ :=
  (source_encode_mem_range hr).mono (fun _ hμ => state_decode hμ)
end ButterflyQueues.PoissonSourceDecoder
