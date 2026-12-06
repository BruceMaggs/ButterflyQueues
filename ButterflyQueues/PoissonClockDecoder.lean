module
public import ButterflyQueues.BypassFiniteStationaryLimits
public import ButterflyQueues.RealRationalCounts
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PoissonClockFlow

instance : StandardBorelSpace Sample := measurableSet_good.standardBorel

instance : Nonempty Sample := by
  have hr : (0 : NNReal) < 1 := zero_lt_one
  have := PoissonOriginCalibration.samplingLaw_probability hr
  obtain ⟨pair, hp⟩ := (ae_good hr).exists
  exact ⟨⟨pair, hp⟩⟩

def encode (sample : Sample) : (ℚ × ℚ) → ENNReal := RealRationalCounts.encode (points sample)

theorem measurable_encode : Measurable encode :=
  RealRationalCounts.measurable_encode.comp (BilateralRenewal.measurable_state.comp measurable_subtypeVal)

theorem encode_injective : Function.Injective encode := by
  intro a b he
  apply Subtype.ext
  exact OrderedPointRecovery.gaps_phase_eq a.property.1.1 b.property.1.1
    a.property.1.2.1 b.property.1.2.1
    (OrderedPointRecovery.eq_of_locallyFinite_encode_eq _ _ a.property.1.2.2 he)

theorem embedding : MeasurableEmbedding encode := measurable_encode.measurableEmbedding encode_injective

/-- Recover a regular indexed clock from the supplied point measure.
The inverse uses a fixed regular fallback off the full-measure image. -/
def decode (events : Measure ℝ) : Sample := embedding.invFun (RealRationalCounts.encode events)

theorem measurable_decode : Measurable decode :=
  embedding.measurable_invFun.comp RealRationalCounts.measurable_encode

@[simp] theorem decode_points (sample : Sample) : decode (points sample) = sample :=
  embedding.leftInverse_invFun sample

theorem decode_preserving {rate : NNReal} (hr : 0 < rate) :
    MeasurePreserving decode (EquilibriumExponential.sourceLaw rate) (law rate) := by
  refine ⟨measurable_decode, ?_⟩
  rw [← (points_preserving hr).map_eq,
    Measure.map_map measurable_decode (points_preserving hr).measurable]
  have he : decode ∘ points = id := funext decode_points
  rw [he, Measure.map_id]

theorem decode_val_ae {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate,
      (decode events).val = PoissonSourceDecoder.decode events := by
  have hm := measurableSet_eq_fun (measurable_subtypeVal.comp measurable_decode) PoissonSourceDecoder.measurable_decode
  rw [← (points_preserving hr).map_eq]
  apply (ae_map_iff (points_preserving hr).measurable.aemeasurable hm).mpr
  apply Eventually.of_forall
  intro sample
  dsimp only [Function.comp_apply]
  rw [decode_points]
  exact (PoissonSourceDecoder.decode_state sample.val sample.property.1).symm

theorem points_decode_ae {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, points (decode events) = events := by
  filter_upwards [decode_val_ae hr, PoissonSourceDecoder.state_decode_ae hr] with events hd hs
  change BilateralRenewal.state (decode events).val = events
  rw [hd]
  exact hs

theorem positive_decode_ae {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate,
      RoutedQueueRestriction.positive (stream (decode events).val (decode events).property) =
        PoissonFutureStream.stream events := by
  have hi := FullMeasureSubtype.inclusion_preserving measurableSet_good (ae_good hr)
  have he := (decode_preserving hr).quasiMeasurePreserving.ae
    (hi.quasiMeasurePreserving.ae (NativePoissonFuture.ae_future_eq hr))
  filter_upwards [he, points_decode_ae hr] with events hc hs
  change NativePoissonFuture.future (decode events).val = _
  change NativePoissonFuture.future (decode events).val =
    PoissonFutureStream.stream (points (decode events)) at hc
  rwa [hs] at hc

theorem family_decode_preserving {ι : Type*} (rates : ι → NNReal) (hr : ∀ i, 0 < rates i) :
    MeasurePreserving (fun events : ι → Measure ℝ => fun i => decode (events i))
      (Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i)))
      (Measure.infinitePi (fun i => law (rates i))) := by
  have : ∀ i, IsProbabilityMeasure (EquilibriumExponential.sourceLaw (rates i)) :=
    fun i => EquilibriumExponential.sourceLaw_probability _
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_decode.comp (measurable_pi_apply i)), ?_⟩
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_decode)]
  exact congrArg Measure.infinitePi (funext (fun i => (decode_preserving (hr i)).map_eq))

end ButterflyQueues.PoissonClockFlow
