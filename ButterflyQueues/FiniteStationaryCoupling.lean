module
public import ButterflyQueues.StationaryCouplingBase
public import ButterflyQueues.FiniteQueueMeasurability
public import ButterflyQueues.JointStationaryNetwork
public import ButterflyQueues.RoutedQueueRestriction

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.FiniteStationaryCoupling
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
  ordered_output : ∀ data v port, Monotone (output data v port)
  state : ℝ → Noise → History d
  measurable_state : ∀ t level q, Measurable (fun data => state t data level q)

attribute [instance] Construction.sampleMeasurableSpace Construction.probability
  Construction.noiseMeasurableSpace Construction.noise_probability

noncomputable def firstArrival {d : ℕ} (data : StationaryCouplingBase.Raw d)
    (v : Address d) (port : Bool) (n : ℕ) : ℝ :=
  StationaryCouplingBase.external data.1 v
    (Nat.nth (fun k : ℕ => data.2 v (k : ℤ) = port) n)

theorem measurable_firstArrival (d : ℕ) (v : Address d) (port : Bool) (n : ℕ) :
    Measurable (fun data : StationaryCouplingBase.Raw d => firstArrival data v port n) :=
  measurable_select _ _
    (fun k => (StationaryCouplingBase.measurable_external d v k).comp measurable_fst)
    (fun k => (measurable_pi_apply (k : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) port n

noncomputable def first {d : ℕ} {rate : ℝ≥0} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : InitialLayer d) : Construction d rate p where
  reference := JointStationaryNetwork.first d hr hp hp' hLoad
  Sample := StationaryCouplingBase.Sample d
  sampleMeasurableSpace := inferInstance
  measure := StationaryCouplingBase.law d rate p
  probability := StationaryCouplingBase.law_probability d hr p hp hp' hLoad
  projection := StationaryCouplingBase.projection
  projection_preserving := StationaryCouplingBase.projection_preserving d hr p hp hp' hLoad
  Noise := StationaryCouplingBase.Raw d
  noiseMeasurableSpace := inferInstance
  noiseLaw := StationaryCouplingBase.rawLaw d rate p
  noise_probability := by
    have := PoissonOriginCalibration.samplingLaw_probability hr
    unfold StationaryCouplingBase.rawLaw
    infer_instance
  noise := StationaryCouplingBase.history
  noise_preserving := StationaryCouplingBase.history_preserving d hr p hp hp' hLoad
  output data v port := TailCoupling.output (initial v port) (firstArrival data v port)
  measurable_output v port n := measurable_output (initial v port) _
    (fun k => measurable_firstArrival d v port k) n
  ordered_output data v port := output_monotone (initial v port) _
  state t data level q := if level = 0 then
    queueWorkload (firstArrival data q.1 q.2) (initial q.1 q.2).clearance t else 0
  measurable_state t level q := by
    by_cases h : level = 0
    · simp only [ite_eq_left h]
      exact measurable_queueWorkload _ (fun _ => (initial q.1 q.2).clearance) t
        (fun k => measurable_firstArrival d q.1 q.2 k) measurable_const
    · simp only [ite_eq_right h]
      exact measurable_const

variable {d : ℕ} {rate : ℝ≥0} {p : unitInterval}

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
    StationaryButterflyStep.Good old.reference.base.input stage (nextMap old pair)}

noncomputable def nextLaw (old : Construction d rate p) (stage : Fin d) : Measure (NextSample old stage) :=
  FullMeasureSubtype.law (old.measure.prod (QueueInput.routingInputLaw (Address d) p))
    {pair | StationaryButterflyStep.Good old.reference.base.input stage (nextMap old pair)}

noncomputable def nextProjection (old : Construction d rate p) (stage : Fin d)
    (sample : NextSample old stage) : StationaryButterflyStep.GoodSample old.reference.base.input stage :=
  ⟨nextMap old sample.val, sample.property⟩

theorem nextProjection_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : Construction d rate p) (stage : Fin d) :
    MeasurePreserving (nextProjection old stage) (nextLaw old stage)
      (StationaryButterflyStep.goodLaw old.reference.base.input stage p) :=
  FullMeasurePullback.preserving (nextMap old) (nextMap_preserving old)
    {pair | StationaryButterflyStep.Good old.reference.base.input stage pair}
    (StationaryButterflyStep.measurableSet_good old.reference.base.input stage)
    (StationaryButterflyStep.ae_good old.reference.base.input stage hr p hp hp' hLoad old.reference.base.rates)

theorem nextLaw_probability (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : Construction d rate p) (stage : Fin d) : IsProbabilityMeasure (nextLaw old stage) := by
  have hFull := StationaryButterflyStep.ae_good old.reference.base.input stage hr p hp hp' hLoad
    old.reference.base.rates
  exact FullMeasureSubtype.law_probability
    ((StationaryButterflyStep.measurableSet_good old.reference.base.input stage).preimage
      (nextMap_preserving old).measurable)
    ((nextMap_preserving old).quasiMeasurePreserving.ae hFull)

noncomputable def nextNoise (old : Construction d rate p) (stage : Fin d)
    (sample : NextSample old stage) : old.Noise × (Address d → ℤ → Bool) :=
  (old.noise sample.val.1, StationaryRouting.shiftFamily sample.val.2 (offset old stage sample.val.1))

theorem nextNoise_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : Construction d rate p) (stage : Fin d) :
    MeasurePreserving (nextNoise old stage) (nextLaw old stage)
      (old.noiseLaw.prod (QueueInput.routingInputLaw (Address d) p)) := by
  have hFull := StationaryButterflyStep.ae_good old.reference.base.input stage hr p hp hp' hLoad
    old.reference.base.rates
  have hInclude := FullMeasureSubtype.inclusion_preserving
    ((StationaryButterflyStep.measurableSet_good old.reference.base.input stage).preimage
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
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : Construction d rate p) (stage : Fin d) (initial : InitialLayer d) :
    Construction d rate p where
  reference := JointStationaryNetwork.next hr hp hp' hLoad old.reference stage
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
  output data v port := TailCoupling.output (initial v port) (nextArrival old stage data v port)
  measurable_output v port n := measurable_output (initial v port) _
    (fun k => measurable_nextArrival old stage v port k) n
  ordered_output data v port := output_monotone (initial v port) _
  state t data level q := if level = old.reference.length then
    queueWorkload (nextArrival old stage data q.1 q.2) (initial q.1 q.2).clearance t
    else old.state t data.1 level q
  measurable_state t level q := by
    by_cases h : level = old.reference.length
    · simp only [ite_eq_left h]
      exact measurable_queueWorkload _ (fun _ => (initial q.1 q.2).clearance) t
        (fun k => measurable_nextArrival old stage q.1 q.2 k) measurable_const
    · simp only [ite_eq_right h]
      exact (old.measurable_state t level q).comp measurable_fst

noncomputable def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    List (Fin d × InitialLayer d) → Construction d rate p → Construction d rate p
  | [], old => old
  | (stage, initial) :: steps, old => iterate hr hp hp' hLoad steps (next hr hp hp' hLoad old stage initial)

theorem iterate_reference (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (steps : List (Fin d × InitialLayer d)) (old : Construction d rate p) :
    (iterate hr hp hp' hLoad steps old).reference =
      JointStationaryNetwork.iterate hr hp hp' hLoad (steps.map Prod.fst) old.reference := by
  induction steps generalizing old with
  | nil => rfl
  | cons step steps ih =>
      obtain ⟨stage, initial⟩ := step
      exact ih (next hr hp hp' hLoad old stage initial)

def steps (d : ℕ) (initial : Fin d → InitialLayer d) : List (Fin d × InitialLayer d) :=
  List.ofFn (fun i : Fin (d - 1) =>
    ((⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ : Fin d),
      initial ⟨i.val + 1, by omega⟩))

theorem steps_stages (d : ℕ) (initial : Fin d → InitialLayer d) :
    (steps d initial).map Prod.fst = JointStationaryNetwork.stages d := by
  simp only [steps, JointStationaryNetwork.stages, List.map_ofFn]
  rfl

/-- A finite-start FIFO butterfly on a common probability space with the
assembled stationary reference. Each next noise law is the previous history
law times a fresh iid routing family, regardless of the alignment offsets. -/
noncomputable def network (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → InitialLayer d) : Construction d rate p :=
  iterate hr hp hp' hLoad (steps d initial) (first hr hp hp' hLoad (initial ⟨0, hd⟩))

theorem network_reference (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → InitialLayer d) :
    (network d hd hr hp hp' hLoad initial).reference =
      JointStationaryNetwork.network d hd hr hp hp' hLoad := by
  rw [network, iterate_reference, steps_stages]
  rfl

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

end ButterflyQueues.FiniteStationaryCoupling
