module
public import ButterflyQueues.MarkedWorkload
public import ButterflyQueues.ConcreteInitialLayer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.RetainedInitialLayer
open Butterfly

abbrev Raw (d : ℕ) := StationaryFirstMerge.Configuration d × ConcreteInitialLayer.Arrays d

noncomputable def encode (d : ℕ) (configuration : StationaryFirstMerge.Configuration d) : Raw d :=
  (configuration, ConcreteInitialLayer.encode configuration)

theorem measurable_encode (d : ℕ) : Measurable (encode d) :=
  measurable_id.prodMk (ConcreteInitialLayer.measurable_encode d)

noncomputable def rawLaw (d : ℕ) (rate : ℝ≥0) (p : unitInterval) : Measure (Raw d) :=
  (StationaryFirstMerge.law d rate p).map (encode d)

def Good {d : ℕ} (raw : Raw d) : Prop := ConcreteInitialLayer.Good raw.2

theorem measurableSet_good (d : ℕ) : MeasurableSet {raw : Raw d | Good raw} :=
  (ConcreteInitialLayer.measurableSet_good d).preimage measurable_snd

theorem arrays_preserving (d : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    MeasurePreserving (fun raw : Raw d => raw.2) (rawLaw d rate p)
      (ConcreteInitialLayer.law d rate p) := by
  refine ⟨measurable_snd, ?_⟩
  rw [rawLaw, Measure.map_map measurable_snd (measurable_encode d)]
  rfl

noncomputable def rawShift {d : ℕ} (h : ℝ) (raw : Raw d) : Raw d :=
  (StationaryFirstMerge.moveOrigin (-h) raw.1, ConcreteInitialLayer.timeShift h raw.2)

theorem measurable_rawShift (d : ℕ) (h : ℝ) : Measurable (@rawShift d h) :=
  ((StationaryFirstMerge.measurable_moveOrigin d (-h)).comp measurable_fst).prodMk
    ((ConcreteInitialLayer.measurable_timeShift d h).comp measurable_snd)

theorem rawShift_good {d : ℕ} (h : ℝ) (raw : Raw d) (hGood : Good raw) :
    Good (rawShift h raw) := ConcreteInitialLayer.good_timeShift raw.2 hGood h

theorem ae_encode_shift (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (h : ℝ) :
    ∀ᵐ configuration ∂StationaryFirstMerge.law d rate p,
      ConcreteInitialLayer.timeShift h (ConcreteInitialLayer.encode configuration) =
        ConcreteInitialLayer.encode (StationaryFirstMerge.moveOrigin (-h) configuration) := by
  have hSet : MeasurableSet {configuration : StationaryFirstMerge.Configuration d |
      ConcreteInitialLayer.timeShift h (ConcreteInitialLayer.encode configuration) =
        ConcreteInitialLayer.encode (StationaryFirstMerge.moveOrigin (-h) configuration)} :=
    measurableSet_eq_fun
      ((ConcreteInitialLayer.measurable_timeShift d h).comp (ConcreteInitialLayer.measurable_encode d))
      ((ConcreteInitialLayer.measurable_encode d).comp (StationaryFirstMerge.measurable_moveOrigin d (-h)))
  rw [← BilateralButterflyConstruction.sourceLaw_map_configuration d hr p]
  apply (ae_map_iff (BilateralButterflyConstruction.measurable_configuration d).aemeasurable hSet).mpr
  filter_upwards [ConcreteInitialLayer.ae_source_properties d hr p hp hp' hLoad] with sources hSources
  funext address port i
  change CanonicalDeparture.enumerate
    ((CanonicalDeparture.points (ConcreteInitialLayer.encodeSources sources address port)).map
      (fun t : ℝ => t + h)) i = _
  rw [hSources.2.2 address port]
  change CanonicalDeparture.enumerate _ i = CanonicalDeparture.enumerate
    (StationaryFirstMerge.departures
      (StationaryFirstMerge.moveOrigin (-h) (BilateralButterflyConstruction.configuration sources))
      address port) i
  rw [StationaryFirstMerge.departures_covariance]
  simp only [sub_neg_eq_add]

theorem rawShift_preserving (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (h : ℝ) :
    MeasurePreserving (@rawShift d h) (rawLaw d rate p) (rawLaw d rate p) := by
  have hCommute : rawShift h ∘ encode d =ᵐ[StationaryFirstMerge.law d rate p]
      encode d ∘ StationaryFirstMerge.moveOrigin (-h) := by
    filter_upwards [ae_encode_shift d hr p hp hp' hLoad h] with configuration hConfiguration
    exact Prod.ext rfl hConfiguration
  refine ⟨measurable_rawShift d h, ?_⟩
  rw [rawLaw, Measure.map_map (measurable_rawShift d h) (measurable_encode d),
    Measure.map_congr hCommute,
    ← Measure.map_map (measurable_encode d) (StationaryFirstMerge.measurable_moveOrigin d (-h)),
    (StationaryFirstMerge.moveOrigin_preserving d hr p (-h)).map_eq]

abbrev Sample (d : ℕ) := {raw : Raw d // Good raw}

noncomputable def law (d : ℕ) (rate : ℝ≥0) (p : unitInterval) : Measure (Sample d) :=
  FullMeasureSubtype.law (rawLaw d rate p) {raw | Good raw}

theorem ae_good (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ raw ∂rawLaw d rate p, Good raw :=
  (arrays_preserving d rate p).quasiMeasurePreserving.ae
    (ConcreteInitialLayer.ae_good d hr p hp hp' hLoad)

theorem law_probability (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    IsProbabilityMeasure (law d rate p) := by
  have := StationaryFirstMerge.law_probability d hr p
  have hRaw : IsProbabilityMeasure (rawLaw d rate p) := by unfold rawLaw; infer_instance
  exact FullMeasureSubtype.law_probability (measurableSet_good d) (ae_good d hr p hp hp' hLoad)

noncomputable def shift {d : ℕ} (h : ℝ) : Sample d → Sample d :=
  FullMeasureSubtype.lift (s := {raw : Raw d | Good raw}) (rawShift h)
    (fun raw hGood => rawShift_good h raw hGood)

noncomputable def input (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    StationaryButterflyStep.Input d (Sample d) (law d rate p) where
  output sample address port := TwoSidedMerge.ofSeparated (sample.val.2 address port)
    (sample.property address port)
  measurable_time address port i := (measurable_pi_apply i).comp
    ((measurable_pi_apply port).comp ((measurable_pi_apply address).comp
      (measurable_snd.comp measurable_subtypeVal)))
  timeShift := shift
  preserving h := FullMeasureSubtype.lift_preserving (measurableSet_good d)
    (ae_good d hr p hp hp' hLoad) (rawShift h) (rawShift_preserving d hr p hp hp' hLoad h)
    (fun raw hGood => rawShift_good h raw hGood)
  offset h sample address port := ConcreteInitialLayer.offset h sample.val.2 address port
  measurable_offset h address port :=
    (ConcreteInitialLayer.measurable_offset d h address port).comp
      (measurable_snd.comp measurable_subtypeVal)
  covariance h sample address port i :=
    ConcreteInitialLayer.timeShift_covariance sample.val.2 sample.property h address port i

noncomputable def layer (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    StationaryLayerClosure.Layer d rate p := by
  have hFull := ae_good d hr p hp hp' hLoad
  have hInclude := FullMeasureSubtype.inclusion_preserving (measurableSet_good d) hFull
  have hArrays := (arrays_preserving d rate p).comp hInclude
  exact
    { Sample := Sample d
      measurableSpace := inferInstance
      measure := law d rate p
      probability := law_probability d hr p hp hp' hLoad
      input := input d hr p hp hp' hLoad
      rates := hArrays.quasiMeasurePreserving.ae (ConcreteInitialLayer.ae_rates d hr p hp hp' hLoad) }

theorem configuration_preserving (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (fun sample : Sample d => sample.val.1)
      (law d rate p) (StationaryFirstMerge.law d rate p) := by
  have hRaw : MeasurePreserving (fun raw : Raw d => raw.1)
      (rawLaw d rate p) (StationaryFirstMerge.law d rate p) := by
    refine ⟨measurable_fst, ?_⟩
    rw [rawLaw, Measure.map_map measurable_fst (measurable_encode d)]
    change (StationaryFirstMerge.law d rate p).map id = _
    exact Measure.map_id
  exact hRaw.comp (FullMeasureSubtype.inclusion_preserving
    (measurableSet_good d) (ae_good d hr p hp hp' hLoad))

theorem ae_workloads_finite (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sample ∂law d rate p, ∀ address port,
      MarkedWorkload.workload (sample.val.1 address port) 0 ≠ ⊤ := by
  have hLocal := MarkedWorkload.ae_firstLevel_finite hr p hp hp' hLoad
  have hConfigurations : ∀ᵐ configuration ∂StationaryFirstMerge.law d rate p,
      ∀ address port, MarkedWorkload.workload (configuration address port) 0 ≠ ⊤ := by
    rw [ae_all_iff]
    intro address
    have := StationaryFirstLevel.law_probability hr p
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address d => StationaryFirstLevel.law rate p) address).quasiMeasurePreserving.ae hLocal
  exact (configuration_preserving d hr p hp hp' hLoad).quasiMeasurePreserving.ae hConfigurations

end ButterflyQueues.RetainedInitialLayer
