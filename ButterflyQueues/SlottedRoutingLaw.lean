module
public import ButterflyQueues.SlottedPoissonBatches
public import ButterflyQueues.NativeFifoHistory
public import ButterflyQueues.NestedRoutingCoordinates
public import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedRoutingLaw
open Butterfly SlottedTime NestedRoutingLaw

/-- Rounding is measurable, including the latent timestamps retained to order
simultaneous arrivals without examining a fresh local routing sequence. -/
theorem measurable_next (c : Clock) : Measurable c.next := by
  unfold Clock.next Clock.down
  exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (Int.measurable_floor.comp (measurable_id.const_mul (c.slots : ℝ)))).div_const _).add_const _

/-- Change only the upstream source coordinate of a nested product history. -/
def mapSource {Ω Ξ ι : Type} (f : Ω → Ξ) : (n : ℕ) → History Ω ι n → History Ξ ι n
  | 0, source => f source
  | n + 1, pair => (mapSource f n pair.1, pair.2)

 theorem mapSource_preserving {Ω Ξ ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} (f : Ω → Ξ) (hf : MeasurePreserving f μ ν)
    (p : unitInterval) (n : ℕ) :
    MeasurePreserving (mapSource (ι := ι) f n) (law μ p n) (law ν p n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.prod (MeasurePreserving.id (QueueInput.routingInputLaw ι p))

/-- Source-dependent changes of routing origins retain the entire joint law,
not merely the one-dimensional Bernoulli marginals. Source observation may
include rounded epochs, batch counts, and latent tie-order timestamps. -/
theorem observed_joint_law {Ω Ξ ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (observe : Ω → Ξ) (hm : Measurable observe)
    (offset : (n : ℕ) → History Ω ι n → ι → ℤ)
    (ho : ∀ n v, Measurable (fun history => offset n history v)) (n : ℕ) :
    MeasurePreserving (mapSource observe n ∘ transform offset n)
      (law μ p n) (law (μ.map observe) p n) :=
  (mapSource_preserving observe ⟨hm, rfl⟩ p n).comp (transform_preserving μ p offset ho n)

variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

/-- Original unshifted sources and marks on the same probability space as
all native stationary queue records. No independent replacement is sampled. -/
def rawHistory : (n : ℕ) → (hn : n < d) →
    (NativeFifoHistory.model hr hp hp' hLoad n hn).Sample →
      History (NativeFifoHistory.Sources d) (Address d) (n + 1)
  | 0, _, sample => sample.val
  | n + 1, _, sample => (rawHistory n (by omega) sample.val.1, sample.val.2)

 theorem rawHistory_preserving (n : ℕ) (hn : n < d) :
    MeasurePreserving (rawHistory hr hp hp' hLoad n hn)
      (NativeFifoHistory.model hr hp hp' hLoad n hn).measure
      (law (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)) p (n + 1)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  induction n with
  | zero =>
    exact FullMeasureSubtype.inclusion_preserving
      (StationaryCouplingBase.measurableSet_good d hr p)
      (StationaryCouplingBase.ae_good d hr p hp hp' hLoad)
  | succ n ih =>
    let old := NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)
    let stage : Fin d := ⟨n, by omega⟩
    have hInclude := FullMeasureSubtype.inclusion_preserving
      ((StationaryButterflyStep.measurableSet_good old.reference.base.input stage).preimage
        (FiniteStationaryCoupling.nextMap_preserving old).measurable)
      ((FiniteStationaryCoupling.nextMap_preserving old).quasiMeasurePreserving.ae
        (StationaryButterflyStep.ae_good old.reference.base.input stage hr p hp hp' hLoad old.reference.base.rates))
    exact ((ih (by omega)).prod (MeasurePreserving.id (QueueInput.routingInputLaw (Address d) p))).comp hInclude

/-- Rounded source point measures, preserving all multiplicities. -/
def roundedSources (c : Clock) (data : NativeFifoHistory.Sources d) : Address d → Measure ℝ :=
  fun v => (BilateralRenewal.state (data v)).map c.next

 theorem measurable_roundedSources (c : Clock) : Measurable (@roundedSources d c) := by
  apply measurable_pi_iff.mpr
  intro v
  exact (Measure.measurable_map _ (measurable_next c)).comp
    (BilateralRenewal.measurable_state.comp (measurable_pi_apply v))

/-- The joint observed source law uses the point-measure rounding map.
It is a pushforward of independent Poisson source point measures. -/
def sourceLaw (c : Clock) (d : ℕ) (rate : NNReal) : Measure (Address d → Measure ℝ) :=
  Measure.infinitePi (fun _ : Address d => (EquilibriumExponential.sourceLaw rate).map
    (fun events : Measure ℝ => events.map c.next))

 include hr in
 theorem sources_preserving (c : Clock) :
    MeasurePreserving (@roundedSources d c)
      (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)) (sourceLaw c d rate) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  refine ⟨measurable_roundedSources c, ?_⟩
  unfold roundedSources
  have hMap := Measure.infinitePi_map_pi
    (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate) (fun _ =>
      (Measure.measurable_map _ (measurable_next c)).comp BilateralRenewal.measurable_state)
  dsimp only [Function.comp_def] at hMap
  rw [hMap]
  unfold sourceLaw
  congr 1
  funext v
  change (PoissonOriginCalibration.samplingLaw rate).map
    ((fun events : Measure ℝ => events.map c.next) ∘ BilateralRenewal.state) = _
  rw [← Measure.map_map (Measure.measurable_map _ (measurable_next c)) BilateralRenewal.measurable_state,
    PoissonOriginCalibration.samplingLaw_map_state hr]

/-- Joint input-and-routing law of the rounded native stationary records.
The original source realization is retained through `rawHistory`; routing
layers remain mutually independent and independent of the whole rounded source. -/
theorem native_joint_law (c : Clock) (n : ℕ) (hn : n < d) :
    MeasurePreserving (mapSource (roundedSources c) (n + 1) ∘ rawHistory hr hp hp' hLoad n hn)
      (NativeFifoHistory.model hr hp hp' hLoad n hn).measure
      (law (sourceLaw c d rate) p (n + 1)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact (mapSource_preserving _ (sources_preserving hr c) p (n + 1)).comp
    (rawHistory_preserving hr hp hp' hLoad n hn)

end ButterflyQueues.SlottedRoutingLaw




