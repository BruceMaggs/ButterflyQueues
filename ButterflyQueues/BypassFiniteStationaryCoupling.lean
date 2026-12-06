module
public import ButterflyQueues.BypassPoissonBoundary
public import ButterflyQueues.FiniteStationaryCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassFiniteStationaryCoupling
open Butterfly TailCoupling JointStationaryNetwork
structure Construction (d : ℕ) (rate : ℝ≥0) (p : unitInterval) where
  reference : StatefulLayer d rate p
  Sample : Type
  [sampleMeasurableSpace : MeasurableSpace Sample]
  measure : Measure Sample
  probability : IsProbabilityMeasure measure
  projection : Sample → reference.base.Sample
  projection_preserving : MeasurePreserving projection measure reference.base.measure
  Noise : Type
  [noiseMeasurableSpace : MeasurableSpace Noise]
  noiseLaw : Measure Noise
  noise_probability : IsProbabilityMeasure noiseLaw
  noise : Sample → Noise
  noise_preserving : MeasurePreserving noise measure noiseLaw
  output : Noise → Address d → Bool → ℕ → ℝ
  measurable_output : ∀ v port n, Measurable (fun data => output data v port n)
  ordered_output : ∀ᵐ data ∂noiseLaw, ∀ v port, Monotone (output data v port)
  state : ℝ → Noise → History d
  measurable_state : ∀ t level q, Measurable (fun data => state t data level q)

attribute [instance] Construction.sampleMeasurableSpace Construction.probability
  Construction.noiseMeasurableSpace Construction.noise_probability

variable {d : ℕ} {rate : ℝ≥0} {p : unitInterval}

/-- A source boundary has no queues. Its cropped output streams retain the
actual external point measures; no replacement Poisson sources are sampled. -/
def source (boundary : StationaryLayerClosure.Layer d rate p) : Construction d rate p where
  reference := BypassJointStationaryNetwork.source boundary
  Sample := boundary.Sample
  measure := boundary.measure
  probability := boundary.probability
  projection := id
  projection_preserving := MeasurePreserving.id _
  Noise := boundary.Sample
  noiseLaw := boundary.measure
  noise_probability := boundary.probability
  noise := id
  noise_preserving := MeasurePreserving.id _
  output data v port := RoutedQueueRestriction.positive (boundary.input.output data v port)
  measurable_output v port n := by
    exact BilateralSelection.measurable_integer_eval _ (boundary.input.measurable_time v port)
      _ ((measurable_timeCut _ (boundary.input.measurable_time v port) 0).add_const (n : ℤ))
  ordered_output := Eventually.of_forall (fun data v port i j hij =>
    (boundary.input.output data v port).ordered (by
      change timeCut (boundary.input.output data v port).time 0 + (i : ℤ) ≤
        timeCut (boundary.input.output data v port).time 0 + (j : ℤ)
      omega))
  state _ _ _ _ := 0
  measurable_state _ _ _ := measurable_const



noncomputable def nextInput (old : Construction d rate p) (stage : Fin d)
    (data : old.Noise) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (old.output data v false) (old.output data (flipBit stage v) true)

theorem measurable_nextInput (old : Construction d rate p) (stage : Fin d) (v : Address d) (n : ℕ) :
    Measurable (fun data => nextInput old stage data v n) :=
  measurable_merge _ _ (old.measurable_output v false)
    (old.measurable_output (flipBit stage v) true) n

noncomputable def referenceInput (old : Construction d rate p) (stage : Fin d)
    (sample : old.Sample) (v : Address d) : TwoSidedMerge.Stream :=
  StationaryButterflyStep.merged old.reference.base.input stage (old.projection sample) v

theorem measurable_referenceInput (old : Construction d rate p) (stage : Fin d)
    (v : Address d) (i : ℤ) :
    Measurable (fun sample => (referenceInput old stage sample v).time i) :=
  (StationaryButterflyStep.measurable_merged old.reference.base.input stage v i).comp
    old.projection_preserving.measurable

noncomputable def referencePositive (old : Construction d rate p) (stage : Fin d)
    (sample : old.Sample) (v : Address d) : ℕ → ℝ :=
  RoutedQueueRestriction.positive (referenceInput old stage sample v)

theorem measurable_referencePositive (old : Construction d rate p) (stage : Fin d)
    (v : Address d) (n : ℕ) :
    Measurable (fun sample => referencePositive old stage sample v n) := by
  exact BilateralSelection.measurable_integer_eval _ (measurable_referenceInput old stage v)
    _ ((measurable_timeCut _ (measurable_referenceInput old stage v) 0).add_const (n : ℤ))

noncomputable def offset (old : Construction d rate p) (stage : Fin d)
    (sample : old.Sample) (v : Address d) : ℤ :=
  let a := referencePositive old stage sample v
  let b := nextInput old stage (old.noise sample) v
  timeCut (referenceInput old stage sample v).time 0 +
    ((alignment a b).1 : ℤ) - ((alignment a b).2 : ℤ)

theorem measurable_offset (old : Construction d rate p) (stage : Fin d) (v : Address d) :
    Measurable (fun sample => offset old stage sample v) := by
  have hAlign := measurable_alignment (fun sample => referencePositive old stage sample v)
    (fun sample => nextInput old stage (old.noise sample) v)
    (measurable_referencePositive old stage v)
    (fun n => (measurable_nextInput old stage v n).comp old.noise_preserving.measurable)
  exact ((measurable_timeCut _ (measurable_referenceInput old stage v) 0).add
    ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hAlign.fst)).sub
      ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hAlign.snd)

noncomputable def nextMap (old : Construction d rate p)
    (pair : old.Sample × (Address d → ℤ → Bool)) :
    StationaryButterflyStep.Sample d old.reference.base.Sample :=
  (old.projection pair.1, pair.2)

theorem nextMap_preserving (old : Construction d rate p) :
    MeasurePreserving (nextMap old)
      (old.measure.prod (QueueInput.routingInputLaw (Address d) p))
      (StationaryButterflyStep.sampleLaw p old.reference.base.measure) :=
  old.projection_preserving.prod (MeasurePreserving.id (QueueInput.routingInputLaw (Address d) p))

abbrev NextSample (old : Construction d rate p) (stage : Fin d) :=
  {pair : old.Sample × (Address d → ℤ → Bool) //
    BypassStationaryLayer.Good old.reference.base.input stage (nextMap old pair)}

noncomputable def nextLaw (old : Construction d rate p) (stage : Fin d) : Measure (NextSample old stage) :=
  FullMeasureSubtype.law (old.measure.prod (QueueInput.routingInputLaw (Address d) p))
    {pair | BypassStationaryLayer.Good old.reference.base.input stage (nextMap old pair)}

noncomputable def nextProjection (old : Construction d rate p) (stage : Fin d)
    (sample : NextSample old stage) : BypassStationaryLayer.GoodSample old.reference.base.input stage :=
  ⟨nextMap old sample.val, sample.property⟩

theorem nextProjection_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (old : Construction d rate p) (stage : Fin d) :
    MeasurePreserving (nextProjection old stage) (nextLaw old stage)
      (BypassStationaryLayer.law old.reference.base.input stage p) :=
  FullMeasurePullback.preserving (nextMap old) (nextMap_preserving old)
    {pair | BypassStationaryLayer.Good old.reference.base.input stage pair}
    (BypassStationaryLayer.measurableSet_good old.reference.base.input stage)
    (BypassStationaryLayer.ae_good old.reference.base.input stage hr p hp hp' hLoad old.reference.base.rates)

theorem nextLaw_probability (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (old : Construction d rate p) (stage : Fin d) : IsProbabilityMeasure (nextLaw old stage) := by
  have hFull := BypassStationaryLayer.ae_good old.reference.base.input stage hr p hp hp' hLoad
    old.reference.base.rates
  exact FullMeasureSubtype.law_probability
    ((BypassStationaryLayer.measurableSet_good old.reference.base.input stage).preimage
      (nextMap_preserving old).measurable)
    ((nextMap_preserving old).quasiMeasurePreserving.ae hFull)

noncomputable def nextNoise (old : Construction d rate p) (stage : Fin d)
    (sample : NextSample old stage) : old.Noise × (Address d → ℤ → Bool) :=
  (old.noise sample.val.1, StationaryRouting.shiftFamily sample.val.2 (offset old stage sample.val.1))

theorem nextNoise_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (old : Construction d rate p) (stage : Fin d) :
    MeasurePreserving (nextNoise old stage) (nextLaw old stage)
      (old.noiseLaw.prod (QueueInput.routingInputLaw (Address d) p)) := by
  have hFull := BypassStationaryLayer.ae_good old.reference.base.input stage hr p hp hp' hLoad
    old.reference.base.rates
  have hInclude := FullMeasureSubtype.inclusion_preserving
    ((BypassStationaryLayer.measurableSet_good old.reference.base.input stage).preimage
      (nextMap_preserving old).measurable)
    ((nextMap_preserving old).quasiMeasurePreserving.ae hFull)
  have hObserve := (AdaptiveRoutingLaw.observe_preserving p old.noise old.noise_preserving.measurable
    (offset old stage) (measurable_offset old stage)).comp hInclude
  rw [old.noise_preserving.map_eq] at hObserve
  exact hObserve

noncomputable def nextArrival (old : Construction d rate p) (stage : Fin d)
    (data : old.Noise × (Address d → ℤ → Bool)) (v : Address d) (port : Bool) : ℕ → ℝ :=
  fun n => nextInput old stage data.1 v (Nat.nth (fun k : ℕ => data.2 v (k : ℤ) = port) n)

theorem measurable_nextArrival (old : Construction d rate p) (stage : Fin d)
    (v : Address d) (port : Bool) (n : ℕ) :
    Measurable (fun data => nextArrival old stage data v port n) :=
  measurable_select _ _ (fun k => (measurable_nextInput old stage v k).comp measurable_fst)
    (fun k => (measurable_pi_apply (k : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) port n

/-- Add the actual finite-start FIFO queues at the next butterfly level.
The stationary reference is left unchanged; the finite protocol uses shifted
fresh marks whose joint history law is proved to be the prescribed product. -/
noncomputable def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (old : Construction d rate p) (stage : Fin d) (initial : InitialLayer d) :
    Construction d rate p where
  reference := BypassJointStationaryNetwork.next hr hp hp' hLoad old.reference stage
  Sample := NextSample old stage
  sampleMeasurableSpace := inferInstance
  measure := nextLaw old stage
  probability := nextLaw_probability hr hp hp' hLoad old stage
  projection := nextProjection old stage
  projection_preserving := nextProjection_preserving hr hp hp' hLoad old stage
  Noise := old.Noise × (Address d → ℤ → Bool)
  noiseMeasurableSpace := inferInstance
  noiseLaw := old.noiseLaw.prod (QueueInput.routingInputLaw (Address d) p)
  noise_probability := inferInstance
  noise := nextNoise old stage
  noise_preserving := nextNoise_preserving hr hp hp' hLoad old stage
  output data v port := if port then TailCoupling.output (initial v port) (nextArrival old stage data v port)
    else nextArrival old stage data v port
  measurable_output v port n := by
    cases port
    · exact measurable_nextArrival old stage v false n
    · exact measurable_output (initial v true) _ (fun k => measurable_nextArrival old stage v true k) n
  ordered_output := by
    have hOld := (Measure.quasiMeasurePreserving_fst
      (μ := old.noiseLaw) (ν := QueueInput.routingInputLaw (Address d) p)).ae old.ordered_output
    have hRouting := (measurePreserving_snd (μ := old.noiseLaw)
      (ν := QueueInput.routingInputLaw (Address d) p)).quasiMeasurePreserving.ae
        (RatedButterfly.ae_goodMarks_family (Address d) p)
    filter_upwards [hOld, hRouting] with data ho hm
    intro v port
    cases port
    · exact (mergeArrivals_monotone _ _ (ho v false) (ho (flipBit stage v) true)).comp
        (Nat.nth_strictMono (routing_infinite_of_density _ _
          (FirstLevelDepartureStreams.port_positive p hp hp' false) ((hm v).2.1 false))).monotone
    · exact output_monotone (initial v true) _
  state t data level q := if level = old.reference.length then
    (if q.2 then queueWorkload (nextArrival old stage data q.1 true) (initial q.1 true).clearance t else 0)
    else old.state t data.1 level q
  measurable_state t level q := by
    by_cases h : level = old.reference.length
    · simp only [ite_eq_left h]
      cases hPort : q.2
      · simp only [hPort, Bool.false_eq_true, ite_false]
        exact measurable_const
      · simp only [hPort, ite_true]
        exact measurable_queueWorkload _ (fun _ => (initial q.1 true).clearance) t
          (fun k => measurable_nextArrival old stage q.1 true k) measurable_const
    · simp only [ite_eq_right h]
      exact (old.measurable_state t level q).comp measurable_fst

noncomputable def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) :
    List (Fin d × InitialLayer d) → Construction d rate p → Construction d rate p
  | [], old => old
  | (stage, initial) :: steps, old => iterate hr hp hp' hLoad steps (next hr hp hp' hLoad old stage initial)

theorem iterate_reference (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (steps : List (Fin d × InitialLayer d)) (old : Construction d rate p) :
    (iterate hr hp hp' hLoad steps old).reference =
      BypassJointStationaryNetwork.iterate hr hp hp' hLoad (steps.map Prod.fst) old.reference := by
  induction steps generalizing old with
  | nil => rfl
  | cons step steps ih =>
      obtain ⟨stage, initial⟩ := step
      exact ih (next hr hp hp' hLoad old stage initial)

noncomputable def finiteSnapshot (model : Construction d rate p) (t : ℝ) (sample : model.Sample) :
    Arc d → ℝ := observe (model.state t (model.noise sample))

theorem measurable_finiteSnapshot (model : Construction d rate p) (t : ℝ) :
    Measurable (finiteSnapshot model t) :=
  measurable_observe.comp ((measurable_pi_iff.mpr (fun level => measurable_pi_iff.mpr
    (fun q => model.measurable_state t level q))).comp model.noise_preserving.measurable)

theorem finiteSnapshot_law (model : Construction d rate p) (t : ℝ) :
    model.measure.map (finiteSnapshot model t) =
      model.noiseLaw.map (fun data => observe (model.state t data)) := by
  have hMeas : Measurable (fun data => observe (model.state t data)) :=
    measurable_observe.comp (measurable_pi_iff.mpr (fun level => measurable_pi_iff.mpr
      (fun q => model.measurable_state t level q)))
  change model.measure.map ((fun data => observe (model.state t data)) ∘ model.noise) = _
  rw [← Measure.map_map hMeas model.noise_preserving.measurable, model.noise_preserving.map_eq]


end ButterflyQueues.BypassFiniteStationaryCoupling
