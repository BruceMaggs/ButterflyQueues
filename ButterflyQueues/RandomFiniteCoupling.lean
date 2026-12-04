module
public import ButterflyQueues.RandomInitialQueue
public import ButterflyQueues.ButterflyStability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.RandomFiniteCoupling
open Butterfly TailCoupling JointStationaryNetwork FiniteStationaryCoupling

abbrev Configuration (d : ℕ) := Fin d → InitialLayer d

theorem measurable_entry (d : ℕ) (slot : Fin d) (v : Address d) (port : Bool) :
    Measurable (fun initial : Configuration d => initial slot v port) :=
  (measurable_pi_apply port).comp ((measurable_pi_apply v).comp (measurable_pi_apply slot))

structure Model (d : ℕ) (rate : ℝ≥0) (p : unitInterval) extends Construction d rate p where
  initial : Noise → Configuration d
  measurable_initial : Measurable initial

variable {d : ℕ} {rate : ℝ≥0} {p : unitInterval}

noncomputable def first (hd : 0 < d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] : Model d rate p := by
  have hSource := StationaryCouplingBase.law_probability d hr p hp hp' hLoad
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hRaw : IsProbabilityMeasure (StationaryCouplingBase.rawLaw d rate p) := by
    unfold StationaryCouplingBase.rawLaw
    infer_instance
  let slot : Fin d := ⟨0, hd⟩
  have hInitial (v : Address d) (port : Bool) : Measurable
      (fun data : Configuration d × StationaryCouplingBase.Raw d => data.1 slot v port) :=
    (measurable_entry d slot v port).comp measurable_fst
  exact
    { reference := JointStationaryNetwork.first d hr hp hp' hLoad
      Sample := Configuration d × StationaryCouplingBase.Sample d
      sampleMeasurableSpace := inferInstance
      measure := ν.prod (StationaryCouplingBase.law d rate p)
      probability := inferInstance
      projection := fun pair => StationaryCouplingBase.projection pair.2
      projection_preserving := (StationaryCouplingBase.projection_preserving d hr p hp hp' hLoad).comp
        (measurePreserving_snd (μ := ν) (ν := StationaryCouplingBase.law d rate p))
      Noise := Configuration d × StationaryCouplingBase.Raw d
      noiseMeasurableSpace := inferInstance
      noiseLaw := ν.prod (StationaryCouplingBase.rawLaw d rate p)
      noise_probability := inferInstance
      noise := fun pair => (pair.1, StationaryCouplingBase.history pair.2)
      noise_preserving := (MeasurePreserving.id ν).prod (StationaryCouplingBase.history_preserving d hr p hp hp' hLoad)
      output data v port := output (data.1 slot v port) (firstArrival data.2 v port)
      measurable_output v port n := measurable_random_output _ (hInitial v port) _
        (fun k => (measurable_firstArrival d v port k).comp measurable_snd) n
      ordered_output data v port := output_monotone _ _
      state t data level q := if level = 0 then
        queueWorkload (firstArrival data.2 q.1 q.2) (data.1 slot q.1 q.2).clearance t else 0
      measurable_state t level q := by
        by_cases h : level = 0
        · simp only [ite_eq_left h]
          exact measurable_queueWorkload _ _ t
            (fun k => (measurable_firstArrival d q.1 q.2 k).comp measurable_snd)
            (InitialQueue.measurable_clearance.comp (hInitial q.1 q.2))
        · simp only [ite_eq_right h]
          exact measurable_const
      initial := Prod.fst
      measurable_initial := measurable_fst }

noncomputable def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : Model d rate p) (stage slot : Fin d) : Model d rate p := by
  have hInitial (v : Address d) (port : Bool) : Measurable
      (fun data : old.Noise × (Address d → ℤ → Bool) => old.initial data.1 slot v port) :=
    ((measurable_entry d slot v port).comp old.measurable_initial).comp measurable_fst
  exact
    { reference := JointStationaryNetwork.next hr hp hp' hLoad old.reference stage
      Sample := NextSample old.toConstruction stage
      sampleMeasurableSpace := inferInstance
      measure := nextLaw old.toConstruction stage
      probability := nextLaw_probability hr hp hp' hLoad old.toConstruction stage
      projection := nextProjection old.toConstruction stage
      projection_preserving := nextProjection_preserving hr hp hp' hLoad old.toConstruction stage
      Noise := old.Noise × (Address d → ℤ → Bool)
      noiseMeasurableSpace := inferInstance
      noiseLaw := old.noiseLaw.prod (QueueInput.routingInputLaw (Address d) p)
      noise_probability := inferInstance
      noise := nextNoise old.toConstruction stage
      noise_preserving := nextNoise_preserving hr hp hp' hLoad old.toConstruction stage
      output data v port := output (old.initial data.1 slot v port)
        (nextArrival old.toConstruction stage data v port)
      measurable_output v port n := measurable_random_output _ (hInitial v port) _
        (fun k => measurable_nextArrival old.toConstruction stage v port k) n
      ordered_output data v port := output_monotone _ _
      state t data level q := if level = old.reference.length then
        queueWorkload (nextArrival old.toConstruction stage data q.1 q.2)
          (old.initial data.1 slot q.1 q.2).clearance t
        else old.state t data.1 level q
      measurable_state t level q := by
        by_cases h : level = old.reference.length
        · simp only [ite_eq_left h]
          exact measurable_queueWorkload _ _ t
            (fun k => measurable_nextArrival old.toConstruction stage q.1 q.2 k)
            (InitialQueue.measurable_clearance.comp (hInitial q.1 q.2))
        · simp only [ite_eq_right h]
          exact (old.measurable_state t level q).comp measurable_fst
      initial := fun data => old.initial data.1
      measurable_initial := old.measurable_initial.comp measurable_fst }

theorem first_matches (hd : 0 < d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    Matches (first hd hr hp hp' hLoad ν).toConstruction := by
  have hSource := StationaryCouplingBase.law_probability d hr p hp hp' hLoad
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hInclude := FullMeasureSubtype.inclusion_preserving (StationaryCouplingBase.measurableSet_good d hr p)
    (StationaryCouplingBase.ae_good d hr p hp hp' hLoad)
  have hSnd := measurePreserving_snd (μ := ν) (ν := StationaryCouplingBase.law d rate p)
  have hSources := ((StationaryCouplingBase.sources_preserving d hr p).comp hInclude).comp hSnd
  have hFamily : ∀ᵐ sources ∂BilateralButterflyConstruction.sourceLaw d rate p,
      ∀ v, FirstLevelSourceRegularity.Regular rate (sources v) := by
    rw [ae_all_iff]
    intro v
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address d => FirstLevelDepartureStreams.samplingLaw rate p) v).quasiMeasurePreserving.ae
      (FirstLevelSourceRegularity.ae_regular hr p hp hp' hLoad)
  have hRegular := hSources.quasiMeasurePreserving.ae hFamily
  have hMarkMap := ((measurePreserving_snd
    (μ := Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate))
    (ν := QueueInput.routingInputLaw (Address d) p)).comp
      (StationaryCouplingBase.history_preserving d hr p hp hp' hLoad)).comp hSnd
  have hMarks := hMarkMap.quasiMeasurePreserving.ae (RatedButterfly.ae_goodMarks_family (Address d) p)
  unfold Matches
  filter_upwards [hRegular, hMarks] with sample hSample hRouting
  let initial := sample.1 (⟨0, hd⟩ : Fin d)
  have hCompare (v : Address d) (port : Bool) := first_port_compare hr hp hp' hLoad initial sample.2 v port
    (hSample v) ((hRouting v).2.1 port)
  refine ⟨fun v port => (hCompare v port).1, fun v port => (hCompare v port).2.1, ?_⟩
  have hCurrent : ∀ᶠ t : ℝ in atTop, ∀ q : Address d × Bool,
      queueWorkload (firstArrival (StationaryCouplingBase.history sample.2) q.1 q.2)
        (initial q.1 q.2).clearance t =
      MarkedWorkload.workload (StationaryFirstLevel.state
        (StationaryCouplingBase.sources sample.2.val q.1) q.2) t :=
    Filter.eventually_all.mpr (fun q => (hCompare q.1 q.2).2.2)
  filter_upwards [hCurrent] with t ht
  funext level q
  change (if level = 0 then
      queueWorkload (firstArrival (StationaryCouplingBase.history sample.2) q.1 q.2)
        (initial q.1 q.2).clearance t else 0) =
    (if level = 0 then MarkedWorkload.workload (StationaryFirstLevel.state
      (StationaryCouplingBase.sources sample.2.val q.1) q.2) t else 0)
  split_ifs
  · exact ht q
  · rfl

theorem next_matches (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : Model d rate p) (stage slot : Fin d) (hMatches : Matches old.toConstruction) :
    Matches (next hr hp hp' hLoad old stage slot).toConstruction := by
  have hFull := StationaryButterflyStep.ae_good old.reference.base.input stage hr p hp hp' hLoad
    old.reference.base.rates
  have hInclude := FullMeasureSubtype.inclusion_preserving
    ((StationaryButterflyStep.measurableSet_good old.reference.base.input stage).preimage
      (nextMap_preserving old.toConstruction).measurable)
    ((nextMap_preserving old.toConstruction).quasiMeasurePreserving.ae hFull)
  have hUpstream := (measurePreserving_fst (μ := old.measure)
    (ν := QueueInput.routingInputLaw (Address d) p)).comp hInclude
  have hOld := hUpstream.quasiMeasurePreserving.ae hMatches
  have hReferenceInclude := FullMeasureSubtype.inclusion_preserving
    (StationaryButterflyStep.measurableSet_good old.reference.base.input stage) hFull
  have hStable := (hReferenceInclude.comp
    (nextProjection_preserving hr hp hp' hLoad old.toConstruction stage)).quasiMeasurePreserving.ae
      (StationaryButterflyStep.backward_drift_of_output_rates old.reference.base.input stage
        hr p hp hp' hLoad old.reference.base.rates)
  have hMarks := ((measurePreserving_snd (μ := old.noiseLaw)
    (ν := QueueInput.routingInputLaw (Address d) p)).comp
      (nextNoise_preserving hr hp hp' hLoad old.toConstruction stage)).quasiMeasurePreserving.ae
        (RatedButterfly.ae_goodMarks_family (Address d) p)
  unfold Matches
  filter_upwards [hOld, hStable, hMarks] with sample hSample hReferenceStable hRouting
  obtain ⟨hTail, hRate, hState⟩ := hSample
  let initial := old.initial (old.noise sample.val.1) slot
  have hCompare (v : Address d) (port : Bool) := next_compare hr hp hp' hLoad old.toConstruction stage initial sample
    hTail hRate (fun v port => hReferenceStable v port)
    (fun v port => (hRouting v).2.1 port) v port
  refine ⟨fun v port => (hCompare v port).1, fun v port => (hCompare v port).2.1, ?_⟩
  have hCurrent : ∀ᶠ t : ℝ in atTop, ∀ q : Address d × Bool,
      queueWorkload (nextArrival old.toConstruction stage (nextNoise old.toConstruction stage sample) q.1 q.2)
        (initial q.1 q.2).clearance t =
      StationaryButterflyStep.queueWorkload old.reference.base.input stage
        (nextProjection old.toConstruction stage sample) t q :=
    Filter.eventually_all.mpr (fun q => (hCompare q.1 q.2).2.2)
  filter_upwards [hState, hCurrent] with t hEarlier hNow
  funext level q
  change (if level = old.reference.length then
      queueWorkload (nextArrival old.toConstruction stage (nextNoise old.toConstruction stage sample) q.1 q.2)
        (initial q.1 q.2).clearance t
      else old.state t (old.noise sample.val.1) level q) =
    (if level = old.reference.length then
      StationaryButterflyStep.queueWorkload old.reference.base.input stage
        (nextProjection old.toConstruction stage sample) t q
      else old.reference.state t (old.projection sample.val.1) level q)
  split_ifs
  · exact hNow q
  · exact congrFun (congrFun hEarlier level) q

noncomputable def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    List (Fin d × Fin d) → Model d rate p → Model d rate p
  | [], old => old
  | (stage, slot) :: steps, old => iterate hr hp hp' hLoad steps (next hr hp hp' hLoad old stage slot)

theorem iterate_matches (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (steps : List (Fin d × Fin d)) (old : Model d rate p) (hMatches : Matches old.toConstruction) :
    Matches (iterate hr hp hp' hLoad steps old).toConstruction := by
  induction steps generalizing old with
  | nil => exact hMatches
  | cons step steps ih =>
      obtain ⟨stage, slot⟩ := step
      exact ih (next hr hp hp' hLoad old stage slot) (next_matches hr hp hp' hLoad old stage slot hMatches)

theorem iterate_reference (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (steps : List (Fin d × Fin d)) (old : Model d rate p) :
    (iterate hr hp hp' hLoad steps old).reference =
      JointStationaryNetwork.iterate hr hp hp' hLoad (steps.map Prod.fst) old.reference := by
  induction steps generalizing old with
  | nil => rfl
  | cons step steps ih =>
      obtain ⟨stage, slot⟩ := step
      exact ih (next hr hp hp' hLoad old stage slot)

def steps (d : ℕ) : List (Fin d × Fin d) := List.ofFn (fun i : Fin (d - 1) =>
  ((⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ : Fin d), ⟨i.val + 1, by omega⟩))

theorem steps_stages (d : ℕ) : (steps d).map Prod.fst = JointStationaryNetwork.stages d := by
  simp only [steps, JointStationaryNetwork.stages, List.map_ofFn]
  rfl

noncomputable def network (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] : Model d rate p :=
  iterate hr hp hp' hLoad (steps d) (first hd hr hp hp' hLoad ν)

theorem network_reference (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    (network d hd hr hp hp' hLoad ν).reference = JointStationaryNetwork.network d hd hr hp hp' hLoad := by
  rw [network, iterate_reference, steps_stages]
  rfl

theorem network_matches (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    Matches (network d hd hr hp hp' hLoad ν).toConstruction :=
  iterate_matches hr hp hp' hLoad (steps d) (first hd hr hp hp' hLoad ν) (first_matches hd hr hp hp' hLoad ν)

theorem first_initial_law (hd : 0 < d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (first hd hr hp hp' hLoad ν).initial
      (first hd hr hp hp' hLoad ν).noiseLaw ν := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hRaw : IsProbabilityMeasure (StationaryCouplingBase.rawLaw d rate p) := by
    unfold StationaryCouplingBase.rawLaw
    infer_instance
  exact measurePreserving_fst

theorem iterate_initial_law (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (steps : List (Fin d × Fin d)) (old : Model d rate p) (ν : Measure (Configuration d))
    (hInitial : MeasurePreserving old.initial old.noiseLaw ν) :
    MeasurePreserving (iterate hr hp hp' hLoad steps old).initial
      (iterate hr hp hp' hLoad steps old).noiseLaw ν := by
  induction steps generalizing old with
  | nil => exact hInitial
  | cons step steps ih =>
      obtain ⟨stage, slot⟩ := step
      exact ih (next hr hp hp' hLoad old stage slot) (hInitial.comp
        (measurePreserving_fst (μ := old.noiseLaw) (ν := QueueInput.routingInputLaw (Address d) p)))

theorem network_initial_law (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (network d hd hr hp hp' hLoad ν).initial
      (network d hd hr hp hp' hLoad ν).noiseLaw ν :=
  iterate_initial_law hr hp hp' hLoad (steps d) (first hd hr hp hp' hLoad ν) ν
    (first_initial_law hd hr hp hp' hLoad ν)

/-- Any probability law on finite initial configurations gives the same
continuous-time stationary limit. No moment or support bound is required. -/
theorem protocol_continuous_tendstoInDistribution (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    TendstoInDistribution
      (fun t : ℝ => protocolSnapshot (network d hd hr hp hp' hLoad ν).toConstruction t) atTop
      (snapshot (JointStationaryNetwork.network d hd hr hp hp' hLoad) 0)
      (fun _ => (network d hd hr hp hp' hLoad ν).noiseLaw)
      (JointStationaryNetwork.network d hd hr hp hp' hLoad).base.measure := by
  let model := network d hd hr hp hp' hLoad ν
  have h := continuous_convergence_of_matches model.toConstruction (network_matches d hd hr hp hp' hLoad ν)
  rw [show model.reference = JointStationaryNetwork.network d hd hr hp hp' hLoad from
    network_reference d hd hr hp hp' hLoad ν] at h
  refine ⟨fun t => (measurable_protocolSnapshot model.toConstruction t).aemeasurable,
    h.aemeasurable_limit, ?_⟩
  have hFunction :
      (fun t : ℝ => (⟨model.noiseLaw.map (protocolSnapshot model.toConstruction t), inferInstance⟩ :
        ProbabilityMeasure (Arc d → ℝ))) =
      (fun t : ℝ => (⟨model.measure.map (finiteSnapshot model.toConstruction t), inferInstance⟩ :
        ProbabilityMeasure (Arc d → ℝ))) := by
    funext t
    apply Subtype.ext
    exact (finiteSnapshot_law model.toConstruction t).symm
  rw [hFunction]
  exact h.tendsto

end ButterflyQueues.RandomFiniteCoupling
