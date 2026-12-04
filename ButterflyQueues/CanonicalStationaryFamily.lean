module
public import ButterflyQueues.ConcreteInitialLayer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

namespace ButterflyQueues.CanonicalStationaryFamily

structure Family (ι : Type*) (mean : ι → ℝ) where
  Sample : Type u
  [measurableSpace : MeasurableSpace Sample]
  measure : Measure Sample
  probability : IsProbabilityMeasure measure
  stream : Sample → ι → TwoSidedMerge.Stream
  measurable_time : ∀ a i, Measurable (fun ω => (stream ω a).time i)
  shift : ℝ → Sample → Sample
  preserving : ∀ h, MeasurePreserving (shift h) measure measure
  offset : ℝ → Sample → ι → ℤ
  measurable_offset : ∀ h a, Measurable (fun ω => offset h ω a)
  covariance : ∀ h ω a i,
    (stream (shift h ω) a).time i = (stream ω a).time (i + offset h ω a) + h
  rates : ∀ᵐ ω ∂measure, ∀ a i,
    Tendsto (fun n : ℕ => (stream ω a).time (i - (n : ℤ)) / (n : ℝ)) atTop (𝓝 (-(mean a)))

attribute [instance] Family.measurableSpace Family.probability

variable {ι Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A stationary point-process family represented by concrete separated
streams on an auxiliary sampling space. -/
structure Source (ν : Measure Ω) (μ : Measure Ξ) (mean : ι → ℝ) where
  sourceMap : Ω → Ξ
  measurable_sourceMap : Measurable sourceMap
  sourceMap_law : ν.map sourceMap = μ
  points : Ξ → ι → Measure ℝ
  measurable_points : ∀ a, Measurable (fun ξ => points ξ a)
  shift : ℝ → Ξ → Ξ
  preserving : ∀ h, MeasurePreserving (shift h) μ μ
  covariance : ∀ h ξ a, points (shift h ξ) a = (points ξ a).map (fun t => t + h)
  represents : ∀ᵐ ω ∂ν, ∀ a, ∃ stream : TwoSidedMerge.Stream,
    TwoSidedMerge.Separated stream.time ∧
    TwoSidedMerge.countingMeasure stream = points (sourceMap ω) a ∧
    ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ)) atTop (𝓝 (-(mean a)))

abbrev Arrays (ι : Type*) := ι → ℤ → ℝ

def Good (arrays : Arrays ι) : Prop := ∀ a, TwoSidedMerge.Separated (arrays a)

def Rates (mean : ι → ℝ) (arrays : Arrays ι) : Prop := ∀ a i,
  Tendsto (fun n : ℕ => arrays a (i - (n : ℤ)) / (n : ℝ)) atTop (𝓝 (-(mean a)))

theorem measurableSet_good [Countable ι] : MeasurableSet {arrays : Arrays ι | Good arrays} := by
  have hSet : {arrays : Arrays ι | Good arrays} =
      ⋂ a : ι, {arrays : Arrays ι | TwoSidedMerge.Separated (arrays a)} := by
    ext arrays
    simp [Good]
  rw [hSet]
  exact MeasurableSet.iInter (fun a => CanonicalDeparture.measurableSet_separated _
    (fun i => (measurable_pi_apply i).comp (measurable_pi_apply a)))

theorem measurableSet_rates [Countable ι] (mean : ι → ℝ) :
    MeasurableSet {arrays : Arrays ι | Rates mean arrays} := by
  have hSet : {arrays : Arrays ι | Rates mean arrays} = ⋂ a : ι, ⋂ i : ℤ,
      {arrays : Arrays ι | Tendsto (fun n : ℕ => arrays a (i - (n : ℤ)) / (n : ℝ))
        atTop (𝓝 (-(mean a)))} := by
    ext arrays
    simp [Rates]
  rw [hSet]
  exact MeasurableSet.iInter (fun a => MeasurableSet.iInter (fun i =>
    measurableSet_tendsto _ (fun n => by
      have h : Measurable (fun arrays : Arrays ι => arrays a (i - (n : ℤ))) :=
        (measurable_pi_apply _).comp (measurable_pi_apply a)
      exact h.div_const (n : ℝ))))

noncomputable def timeShift (h : ℝ) (arrays : Arrays ι) : Arrays ι :=
  fun a => CanonicalDeparture.enumerate
    ((CanonicalDeparture.points (arrays a)).map (fun t => t + h))

theorem measurable_timeShift (h : ℝ) : Measurable (@timeShift ι h) := by
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  exact measurable_pi_iff.mpr (fun a => measurable_pi_iff.mpr (fun i =>
    (CanonicalDeparture.measurable_enumerate i).comp
      ((Measure.measurable_map _ hMap).comp (CanonicalDeparture.measurable_points _
        (fun j => (measurable_pi_apply j).comp (measurable_pi_apply a))))))

noncomputable def offset (h : ℝ) (arrays : Arrays ι) (a : ι) : ℤ :=
  CanonicalDeparture.normalizationOffset (fun j => arrays a j + h)

theorem measurable_offset (h : ℝ) (a : ι) :
    Measurable (fun arrays : Arrays ι => offset h arrays a) := by
  apply CanonicalDeparture.measurable_normalizationOffset
  intro i
  have hA : Measurable (fun arrays : Arrays ι => arrays a i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply a)
  exact hA.add_const h

theorem good_shift (arrays : Arrays ι) (hGood : Good arrays) (h : ℝ) : Good (timeShift h arrays) :=
  by
  intro a
  change TwoSidedMerge.Separated (CanonicalDeparture.enumerate
    ((CanonicalDeparture.points (arrays a)).map (fun t => t + h)))
  rw [← CanonicalDeparture.points_translate]
  exact CanonicalDeparture.enumerate_separated _
    (CanonicalDeparture.separated_translate _ (hGood a) h)

namespace Source
variable {ν : Measure Ω} {μ : Measure Ξ} {mean : ι → ℝ}

noncomputable def encode (source : Source ν μ mean) (ξ : Ξ) : Arrays ι :=
  fun a => CanonicalDeparture.enumerate (source.points ξ a)

theorem measurable_encode (source : Source ν μ mean) : Measurable source.encode :=
  measurable_pi_iff.mpr (fun a => measurable_pi_iff.mpr (fun i =>
    (CanonicalDeparture.measurable_enumerate i).comp (source.measurable_points a)))

noncomputable def law (source : Source ν μ mean) : Measure (Arrays ι) := μ.map source.encode

theorem law_probability [IsProbabilityMeasure μ] (source : Source ν μ mean) :
    IsProbabilityMeasure source.law := by unfold law; infer_instance

theorem map_source (source : Source ν μ mean) :
    ν.map (source.encode ∘ source.sourceMap) = source.law := by
  rw [← Measure.map_map source.measurable_encode source.measurable_sourceMap, source.sourceMap_law]
  rfl

theorem ae_properties (source : Source ν μ mean) : ∀ᵐ ω ∂ν,
    Good (source.encode (source.sourceMap ω)) ∧ Rates mean (source.encode (source.sourceMap ω)) ∧
    ∀ a, CanonicalDeparture.points (source.encode (source.sourceMap ω) a) =
      source.points (source.sourceMap ω) a := by
  filter_upwards [source.represents] with ω hω
  have hAll : ∀ a, TwoSidedMerge.Separated (source.encode (source.sourceMap ω) a) ∧
      (∀ i : ℤ, Tendsto
        (fun n : ℕ => source.encode (source.sourceMap ω) a (i - (n : ℤ)) / (n : ℝ))
          atTop (𝓝 (-(mean a)))) ∧
      CanonicalDeparture.points (source.encode (source.sourceMap ω) a) =
        source.points (source.sourceMap ω) a := by
    intro a
    obtain ⟨stream, hSep, hCount, hRate⟩ := hω a
    have hPoints : CanonicalDeparture.points stream.time = source.points (source.sourceMap ω) a :=
      hCount
    simp only [encode]
    rw [← hPoints]
    exact ⟨CanonicalDeparture.enumerate_separated stream.time hSep,
      CanonicalDeparture.enumerate_past_average stream.time hSep _ hRate,
      CanonicalDeparture.points_enumerate stream.time hSep⟩
  exact ⟨fun a => (hAll a).1, fun a => (hAll a).2.1, fun a => (hAll a).2.2⟩

theorem ae_good [Countable ι] (source : Source ν μ mean) : ∀ᵐ arrays ∂source.law, Good arrays := by
  rw [← source.map_source]
  apply (ae_map_iff (source.measurable_encode.comp source.measurable_sourceMap).aemeasurable
    measurableSet_good).mpr
  filter_upwards [source.ae_properties] with ω hω
  exact hω.1

theorem ae_rates [Countable ι] (source : Source ν μ mean) :
    ∀ᵐ arrays ∂source.law, Rates mean arrays := by
  rw [← source.map_source]
  apply (ae_map_iff (source.measurable_encode.comp source.measurable_sourceMap).aemeasurable
    (measurableSet_rates mean)).mpr
  filter_upwards [source.ae_properties] with ω hω
  exact hω.2.1

theorem shift_preserving (source : Source ν μ mean) (h : ℝ) :
    MeasurePreserving (@timeShift ι h) source.law source.law := by
  have hCommute : timeShift h ∘ source.encode ∘ source.sourceMap =ᵐ[ν]
      source.encode ∘ source.shift h ∘ source.sourceMap := by
    filter_upwards [source.ae_properties] with ω hω
    funext a i
    change CanonicalDeparture.enumerate
      ((CanonicalDeparture.points (source.encode (source.sourceMap ω) a)).map (fun t => t + h)) i =
        _
    rw [hω.2.2 a]
    change CanonicalDeparture.enumerate _ i = CanonicalDeparture.enumerate
      (source.points (source.shift h (source.sourceMap ω)) a) i
    rw [source.covariance]
  refine ⟨measurable_timeShift h, ?_⟩
  calc
    source.law.map (timeShift h) = (ν.map (source.encode ∘ source.sourceMap)).map (timeShift h) :=
      by
      rw [source.map_source]
    _ = ν.map (timeShift h ∘ source.encode ∘ source.sourceMap) := by
      rw [Measure.map_map (measurable_timeShift h)
        (source.measurable_encode.comp source.measurable_sourceMap)]
    _ = ν.map (source.encode ∘ source.shift h ∘ source.sourceMap) := Measure.map_congr hCommute
    _ = ((ν.map source.sourceMap).map (source.shift h)).map source.encode := by
      rw [Measure.map_map source.measurable_encode (source.preserving h).measurable,
        Measure.map_map (source.measurable_encode.comp (source.preserving h).measurable)
          source.measurable_sourceMap]
      rfl
    _ = source.law := by rw [source.sourceMap_law, (source.preserving h).map_eq]; rfl

abbrev GoodSample (_source : Source ν μ mean) := {arrays : Arrays ι // Good arrays}

noncomputable def goodLaw (source : Source ν μ mean) : Measure source.GoodSample :=
  FullMeasureSubtype.law source.law {arrays | Good arrays}

noncomputable def family [Countable ι] [IsProbabilityMeasure μ] (source : Source ν μ mean) :
    Family ι mean := by
  have := source.law_probability
  refine
    { Sample := source.GoodSample
      measurableSpace := inferInstance
      measure := source.goodLaw
      probability := FullMeasureSubtype.law_probability measurableSet_good source.ae_good
      stream := fun ω a => TwoSidedMerge.ofSeparated (ω.val a) (ω.property a)
      measurable_time := fun a i => (measurable_pi_apply i).comp
        ((measurable_pi_apply a).comp measurable_subtypeVal)
      shift := fun h => FullMeasureSubtype.lift (s := {arrays | Good arrays}) (timeShift h)
        (fun arrays hGood => good_shift arrays hGood h)
      preserving := fun h => FullMeasureSubtype.lift_preserving measurableSet_good source.ae_good
        (timeShift h) (source.shift_preserving h) (fun arrays hGood => good_shift arrays hGood h)
      offset := fun h ω a => offset h ω.val a
      measurable_offset := fun h a => (measurable_offset h a).comp measurable_subtypeVal
      covariance := fun h ω a i => CanonicalDeparture.enumerate_translate _ (ω.property a) h i
      rates := ?_ }
  exact (FullMeasureSubtype.inclusion_preserving measurableSet_good
    source.ae_good).quasiMeasurePreserving.ae
    source.ae_rates

theorem family_points_law [Countable ι] [IsProbabilityMeasure μ] (source : Source ν μ mean) :
    source.family.measure.map (fun ω => fun a =>
      TwoSidedMerge.countingMeasure (source.family.stream ω a)) = μ.map source.points := by
  let observe : Arrays ι → ι → Measure ℝ := fun arrays a => CanonicalDeparture.points (arrays a)
  have hObserve : Measurable observe := measurable_pi_iff.mpr (fun a =>
    CanonicalDeparture.measurable_points _ (fun i =>
      (measurable_pi_apply i).comp (measurable_pi_apply a)))
  have hPoints : Measurable source.points := measurable_pi_iff.mpr source.measurable_points
  have hEquality : observe ∘ source.encode ∘ source.sourceMap =ᵐ[ν]
      source.points ∘ source.sourceMap := by
    filter_upwards [source.ae_properties] with ω hω
    funext a
    exact hω.2.2 a
  have hRaw : source.law.map observe = μ.map source.points := by
    calc
      source.law.map observe = (ν.map (source.encode ∘ source.sourceMap)).map observe := by
        rw [source.map_source]
      _ = ν.map (observe ∘ source.encode ∘ source.sourceMap) := by
        rw [Measure.map_map hObserve (source.measurable_encode.comp source.measurable_sourceMap)]
      _ = ν.map (source.points ∘ source.sourceMap) := Measure.map_congr hEquality
      _ = μ.map source.points := by
        rw [← Measure.map_map hPoints source.measurable_sourceMap, source.sourceMap_law]
  change source.goodLaw.map (observe ∘ ((↑) : source.GoodSample → Arrays ι)) = _
  have hInclusion : MeasurePreserving ((↑) : source.GoodSample → Arrays ι)
      source.goodLaw source.law :=
    FullMeasureSubtype.inclusion_preserving measurableSet_good source.ae_good
  rw [← Measure.map_map hObserve measurable_subtypeVal, hInclusion.map_eq]
  exact hRaw

end Source
end ButterflyQueues.CanonicalStationaryFamily
