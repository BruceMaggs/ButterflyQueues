module
public import ButterflyQueues.BypassRatedButterfly
public import ButterflyQueues.StationaryLayerClosure
public import ButterflyQueues.StationaryWorkloadLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassStationaryLayer
open Butterfly StationaryButterflyStep
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def queueArrival (input : Input d Ω μ) (stage : Fin d) (pair : Sample d Ω)
    (address : Address d) (port : Bool) (i : ℤ) : ℝ :=
  (merged input stage pair.1 address).time (BilateralSelection.index (pair.2 address) port i)

theorem measurable_queueArrival (input : Input d Ω μ) (stage : Fin d)
    (address : Address d) (port : Bool) (i : ℤ) :
    Measurable (fun pair => queueArrival input stage pair address port i) :=
  BilateralSelection.measurable_integer_eval
    (fun pair : Sample d Ω => (merged input stage pair.1 address).time)
    (fun j => (measurable_merged input stage address j).comp measurable_fst) _
    (BilateralSelection.measurable_index (fun pair : Sample d Ω => pair.2 address)
      (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply address).comp measurable_snd)) port i)

def indexedOutput (input : Input d Ω μ) (stage : Fin d) (pair : Sample d Ω)
    (address : Address d) (port : Bool) : ℤ → ℝ :=
  if port then StationaryButterflyStep.indexedOutput input stage pair address true
  else queueArrival input stage pair address false

theorem measurable_indexedOutput (input : Input d Ω μ) (stage : Fin d)
    (address : Address d) (port : Bool) (i : ℤ) :
    Measurable (fun pair => indexedOutput input stage pair address port i) := by
  cases port
  · exact measurable_queueArrival input stage address false i
  · exact StationaryButterflyStep.measurable_indexedOutput input stage address true i

def Good (input : Input d Ω μ) (stage : Fin d) (pair : Sample d Ω) : Prop :=
  (∀ address port, BilateralSelection.Recurs (pair.2 address) port) ∧
    ∀ address i, BddAbove (Set.range (Loynes.pastSum (increment input stage true pair address) i))

theorem measurableSet_good (input : Input d Ω μ) (stage : Fin d) :
    MeasurableSet {pair | Good input stage pair} := by
  have hRec (address : Address d) (port : Bool) :
      MeasurableSet {pair : Sample d Ω | BilateralSelection.Recurs (pair.2 address) port} :=
    BilateralSelection.measurableSet_recurs _ (fun i =>
      (measurable_pi_apply i).comp ((measurable_pi_apply address).comp measurable_snd)) port
  have hBound (address : Address d) : MeasurableSet {pair : Sample d Ω |
      ∀ i, BddAbove (Set.range (Loynes.pastSum (increment input stage true pair address) i))} :=
    RoutedFifo.measurableSet_bounded_past _ (measurable_increment input stage true address)
  have he : {pair | Good input stage pair} =
      (⋂ address : Address d, ⋂ port : Bool, {pair | BilateralSelection.Recurs (pair.2 address) port}) ∩
        (⋂ address : Address d, {pair | ∀ i,
          BddAbove (Set.range (Loynes.pastSum (increment input stage true pair address) i))}) := by
    ext pair
    simp [Good]
  rw [he]
  exact (MeasurableSet.iInter (fun address => MeasurableSet.iInter (hRec address))).inter
    (MeasurableSet.iInter hBound)

theorem good_timeShift (input : Input d Ω μ) (stage : Fin d) (pair : Sample d Ω)
    (hg : Good input stage pair) (h : ℝ) : Good input stage (timeShift input stage h pair) := by
  refine ⟨fun address port => BilateralSelection.recurs_shift _ _ _ (hg.1 address port), ?_⟩
  intro address i
  have hArrival : (merged input stage (input.timeShift h pair.1) address).time =
      fun j => (merged input stage pair.1 address).time (j + offset input stage h pair.1 address) + h :=
    funext (merged_covariance input stage h pair.1 address)
  have hIncrement : increment input stage true (timeShift input stage h pair) address =
      fun j => increment input stage true pair address (j + offset input stage h pair.1 address) := by
    change RoutedFifo.increment (merged input stage (input.timeShift h pair.1) address).time
      (StationaryRouting.shift (pair.2 address) (offset input stage h pair.1 address)) true = _
    rw [hArrival, RoutedFifo.increment_relabel_translate]
    rfl
  have hPast : Loynes.pastSum (increment input stage true (timeShift input stage h pair) address) i =
      Loynes.pastSum (increment input stage true pair address) (i + offset input stage h pair.1 address) := by
    funext n
    rw [hIncrement]
    unfold Loynes.pastSum
    apply Finset.sum_congr rfl
    intro j _
    change increment input stage true pair address (i - 1 - (j : ℤ) +
      offset input stage h pair.1 address) =
        increment input stage true pair address (i + offset input stage h pair.1 address - 1 - (j : ℤ))
    exact congrArg (increment input stage true pair address) (by omega)
  rw [hPast]
  exact hg.2 address _

theorem ae_good [IsProbabilityMeasure μ] (input : Input d Ω μ) (stage : Fin d)
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (hRates : ∀ᵐ ω ∂μ, OutputRates input rate p ω) :
    ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair := by
  have hUp := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := QueueInput.routingInputLaw (Address d) p)).ae hRates
  have hMarks := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address d) p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address d) p)
  filter_upwards [hUp, hMarks] with pair hPair hm
  refine ⟨?_, ?_⟩
  · intro address port
    have hPos := FirstLevelDepartureStreams.port_positive p hp hp' port
    exact ⟨routing_infinite_of_density _ _ hPos ((hm address).2.1 port),
      routing_infinite_of_density _ _ hPos ((hm address).2.2 port)⟩
  · intro address i
    exact Loynes.pastSum_bounded _ _ (RoutedFifo.stable_of_average _ _ _ _ _
      (BypassRatedButterfly.diagonal_load hr hLoad)
      (merged_average input stage hr p hp hp' pair.1 hPair address) ((hm address).1 true) i)

abbrev GoodSample (input : Input d Ω μ) (stage : Fin d) := {pair : Sample d Ω // Good input stage pair}

def law (input : Input d Ω μ) (stage : Fin d) (p : unitInterval) : Measure (GoodSample input stage) :=
  FullMeasureSubtype.law (sampleLaw p μ) {pair | Good input stage pair}

def shift (input : Input d Ω μ) (stage : Fin d) (h : ℝ) : GoodSample input stage → GoodSample input stage :=
  FullMeasureSubtype.lift (s := {pair | Good input stage pair}) (timeShift input stage h)
    (fun pair hg => good_timeShift input stage pair hg h)

def regularOutput (input : Input d Ω μ) (stage : Fin d) (pair : GoodSample input stage)
    (address : Address d) (port : Bool) : TwoSidedMerge.Stream :=
  if port then TwoSidedMerge.ofSeparated
    (StationaryButterflyStep.indexedOutput input stage pair.val address true)
    (RoutedFifo.separated_selectedDeparture (merged input stage pair.val.1 address).time
      (pair.val.2 address) true (pair.property.2 address) (pair.property.1 address true))
  else BilateralSelection.selectedStream (merged input stage pair.val.1 address)
    (pair.val.2 address) false (pair.property.1 address false)

@[simp] theorem regularOutput_time (input : Input d Ω μ) (stage : Fin d) (pair : GoodSample input stage)
    (address : Address d) (port : Bool) (i : ℤ) :
    (regularOutput input stage pair address port).time i = indexedOutput input stage pair.val address port i := by
  cases port <;> rfl

theorem queueArrival_covariance (input : Input d Ω μ) (stage : Fin d) (h : ℝ)
    (pair : Sample d Ω) (address : Address d) (port : Bool)
    (hRec : BilateralSelection.Recurs (pair.2 address) port) (i : ℤ) :
    queueArrival input stage (timeShift input stage h pair) address port i =
      queueArrival input stage pair address port (i + outputOffset input stage h pair address port) + h := by
  change (merged input stage (input.timeShift h pair.1) address).time
    (BilateralSelection.index (StationaryRouting.shift (pair.2 address)
      (offset input stage h pair.1 address)) port i) = _
  rw [merged_covariance]
  rw [BilateralSelection.index_shift _ _ _ hRec (BilateralSelection.recurs_shift _ _ _ hRec)]
  rfl

theorem indexedOutput_covariance (input : Input d Ω μ) (stage : Fin d) (h : ℝ)
    (pair : Sample d Ω) (address : Address d) (port : Bool)
    (hRec : BilateralSelection.Recurs (pair.2 address) port) (i : ℤ) :
    indexedOutput input stage (timeShift input stage h pair) address port i =
      indexedOutput input stage pair address port (i + outputOffset input stage h pair address port) + h := by
  cases port
  · exact queueArrival_covariance input stage h pair address false hRec i
  · exact StationaryButterflyStep.indexedOutput_covariance input stage pair h address true hRec i

def outputInput [IsProbabilityMeasure μ] (input : Input d Ω μ) (stage : Fin d) (p : unitInterval)
    (hFull : ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair) :
    Input d (GoodSample input stage) (law input stage p) where
  output := regularOutput input stage
  measurable_time address port i := by
    simp only [regularOutput_time]
    exact (measurable_indexedOutput input stage address port i).comp measurable_subtypeVal
  timeShift := shift input stage
  preserving h := FullMeasureSubtype.lift_preserving (measurableSet_good input stage) hFull
    (timeShift input stage h) (timeShift_preserving input stage p h)
      (fun pair hg => good_timeShift input stage pair hg h)
  offset h pair address port := outputOffset input stage h pair.val address port
  measurable_offset h address port :=
    (measurable_outputOffset input stage h address port).comp measurable_subtypeVal
  covariance h pair address port i := by
    simp only [regularOutput_time]
    exact indexedOutput_covariance input stage h pair.val address port (pair.property.1 address port) i

theorem output_rates [IsProbabilityMeasure μ] (input : Input d Ω μ) (stage : Fin d)
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (hRates : ∀ᵐ ω ∂μ, OutputRates input rate p ω)
    (hFull : ∀ᵐ pair ∂sampleLaw p μ, Good input stage pair) :
    ∀ᵐ pair ∂law input stage p, OutputRates (outputInput input stage p hFull) rate p pair := by
  have hInc := FullMeasureSubtype.inclusion_preserving (measurableSet_good input stage) hFull
  have hUp := hInc.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := QueueInput.routingInputLaw (Address d) p)).ae hRates)
  have hMarks := hInc.quasiMeasurePreserving.ae ((measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address d) p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address d) p))
  filter_upwards [hUp, hMarks] with pair ha hm
  intro address port i
  change Tendsto (fun n : ℕ => (regularOutput input stage pair address port).time
    (i - (n : ℤ)) / (n : ℝ)) _ _
  have hArrival := merged_average input stage hr p hp hp' pair.val.1 ha address
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  cases port
  · exact BilateralSelection.selected_past_average _ _ _ _ _ hPositive hArrival
      (pair.property.1 address false) ((hm address).2.2 false) i
  · exact RoutedFifo.selectedDeparture_past_average _ _ _ _ _ hPositive
      (BypassRatedButterfly.diagonal_load hr hLoad) hArrival ((hm address).1 true)
      (pair.property.1 address true) ((hm address).2.2 true) i

/-- A concrete stationary mixed FIFO extension. Its only load hypothesis is
the diagonal load; no stability condition is imposed on straight transfers. -/
def next {rate : NNReal} {p : unitInterval} (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (old : StationaryLayerClosure.Layer d rate p) (stage : Fin d) :
    StationaryLayerClosure.Layer d rate p := by
  have hf := ae_good old.input stage hr p hp hp' hLoad old.rates
  have hpμ : IsProbabilityMeasure (sampleLaw (dimension := d) p old.measure) := by
    unfold sampleLaw
    infer_instance
  exact { Sample := GoodSample old.input stage
          measure := law old.input stage p
          probability := FullMeasureSubtype.law_probability (measurableSet_good old.input stage) hf
          input := outputInput old.input stage p hf
          rates := output_rates old.input stage hr p hp hp' hLoad old.rates hf }

end ButterflyQueues.BypassStationaryLayer
