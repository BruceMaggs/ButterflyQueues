module
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ButterflyQueues.PoissonDeparture

/-- Joint count law on disjoint sets; this specifies the entire point
process, including independent increments, rather than its intensity alone. -/
noncomputable def jointCountLaw {k : ℕ} (rate : ℝ≥0) (sets : Fin k → Set ℝ) :
    Measure (Fin k → ℝ≥0∞) :=
  Measure.infinitePi (fun i => (poissonMeasure (rate * (volume (sets i)).toNNReal)).map
    (fun n : ℕ => (n : ℝ≥0∞)))

structure IsPoisson {Ω : Type*} [MeasurableSpace Ω]
    (events : Ω → Measure ℝ) (rate : ℝ≥0) (μ : Measure Ω) : Prop where
  measurable : Measurable events
  joint_counts : ∀ (k : ℕ) (sets : Fin k → Set ℝ),
    (∀ i, MeasurableSet (sets i)) → Pairwise (fun i j => Disjoint (sets i) (sets j)) →
    (∀ i, volume (sets i) ≠ ⊤) →
    HasLaw (fun ω i => events ω (sets i)) (jointCountLaw rate sets) μ

noncomputable def reflect (events : Measure ℝ) : Measure ℝ := events.map (fun t => -t)

theorem measurable_reflect : Measurable reflect := Measure.measurable_map _ measurable_neg

theorem reflect_reflect (events : Measure ℝ) : reflect (reflect events) = events := by
  rw [reflect, reflect, Measure.map_map measurable_neg measurable_neg]
  have hId : (fun t : ℝ => -t) ∘ (fun t : ℝ => -t) = id := by
    funext t
    exact neg_neg t
  rw [hId, Measure.map_id]

theorem IsPoisson.precomp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {events : Ω → Measure ℝ} {rate : ℝ≥0} {μ : Measure Ω} {ν : Measure Ξ}
    (h : IsPoisson events rate μ) (f : Ξ → Ω) (hf : MeasurePreserving f ν μ) :
    IsPoisson (events ∘ f) rate ν := by
  refine ⟨h.measurable.comp hf.measurable, ?_⟩
  intro k sets hSets hDisjoint hFinite
  have hc : Measurable (fun ω i => events ω (sets i)) :=
    measurable_pi_iff.mpr (fun i => (Measure.measurable_coe (hSets i)).comp h.measurable)
  refine ⟨(hc.comp hf.measurable).aemeasurable, ?_⟩
  change ν.map ((fun ω i => events ω (sets i)) ∘ f) = _
  rw [← Measure.map_map hc hf.measurable, hf.map_eq]
  exact (h.joint_counts k sets hSets hDisjoint hFinite).map_eq

theorem IsPoisson.reflected {Ω : Type*} [MeasurableSpace Ω]
    {events : Ω → Measure ℝ} {rate : ℝ≥0} {μ : Measure Ω}
    (h : IsPoisson events rate μ) : IsPoisson (reflect ∘ events) rate μ := by
  refine ⟨measurable_reflect.comp h.measurable, ?_⟩
  intro k sets hSets hDisjoint hFinite
  let negSets : Fin k → Set ℝ := fun i => (fun t : ℝ => -t) ⁻¹' sets i
  have hNegSets (i : Fin k) : MeasurableSet (negSets i) := (hSets i).preimage measurable_neg
  have hVolume (i : Fin k) : volume (negSets i) = volume (sets i) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage (hSets i).nullMeasurableSet
  have hNegDisjoint : Pairwise (fun i j => Disjoint (negSets i) (negSets j)) := by
    intro i j hij
    exact (hDisjoint hij).preimage _
  have hLaw := h.joint_counts k negSets hNegSets hNegDisjoint (fun i => by rw [hVolume]; exact hFinite i)
  have hCount : (fun ω i => (reflect (events ω)) (sets i)) = fun ω i => events ω (negSets i) := by
    funext ω i
    exact Measure.map_apply measurable_neg (hSets i)
  have hTarget : jointCountLaw rate negSets = jointCountLaw rate sets := by
    unfold jointCountLaw
    simp_rw [hVolume]
  refine ⟨(measurable_pi_iff.mpr (fun i => (Measure.measurable_coe (hSets i)).comp
    (measurable_reflect.comp h.measurable))).aemeasurable, ?_⟩
  change μ.map (fun ω i => reflect (events ω) (sets i)) = _
  rw [hCount, hLaw.map_eq, hTarget]

theorem IsPoisson.congr {Ω : Type*} [MeasurableSpace Ω]
    {events other : Ω → Measure ℝ} {rate : ℝ≥0} {μ : Measure Ω}
    (h : IsPoisson events rate μ) (hOther : Measurable other) (hEq : events =ᵐ[μ] other) :
    IsPoisson other rate μ := by
  refine ⟨hOther, ?_⟩
  intro k sets hSets hDisjoint hFinite
  refine ⟨(measurable_pi_iff.mpr (fun i => (Measure.measurable_coe (hSets i)).comp hOther)).aemeasurable, ?_⟩
  rw [← (h.joint_counts k sets hSets hDisjoint hFinite).map_eq]
  apply Measure.map_congr
  filter_upwards [hEq] with ω hω
  rw [hω]

/-- Time reversal exchanges entire arrival and departure point measures.
Once this identity is proved for a queue, Poisson output follows with the
same rate and all independent-increment assertions. -/
theorem poisson_departures_of_time_reversal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrivals departures : Ω → Measure ℝ} {rate : ℝ≥0}
    (hInput : IsPoisson arrivals rate μ) (hDepartures : Measurable departures)
    (reverse : Ω → Ω) (hReverse : MeasurePreserving reverse μ μ)
    (hSwap : departures =ᵐ[μ] fun ω => reflect (arrivals (reverse ω))) :
    IsPoisson departures rate μ :=
  ((hInput.precomp reverse hReverse).reflected).congr hDepartures hSwap.symm

noncomputable def future (events : Measure ℝ) : Measure ℝ := events.restrict (Set.Ioi 0)
noncomputable def past (events : Measure ℝ) : Measure ℝ := events.restrict (Set.Iio 0)

theorem measurable_future : Measurable future := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simpa only [future, Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioi)

theorem measurable_past : Measurable past := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simpa only [past, Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Iio)

theorem past_reflect (events : Measure ℝ) : past (reflect events) = reflect (future events) := by
  unfold past reflect future
  rw [Measure.restrict_map measurable_neg measurableSet_Iio]
  have hSet : (fun t : ℝ => -t) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_zero]
  rw [hSet]

/-- At a deterministic time cut, the state is independent of subsequent
arrivals and is also independent of preceding departures. -/
structure QuasiReversibleAtZero {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (state : Ω → S) (arrivals departures : Ω → Measure ℝ) (μ : Measure Ω) : Prop where
  future_input : IndepFun state (future ∘ arrivals) μ
  past_output : IndepFun state (past ∘ departures) μ

theorem indep_precomp_preserving {Ω Ξ S T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → S} {g : Ω → T}
    (hf : Measurable f) (hg : Measurable g) (hIndep : IndepFun f g μ)
    (reverse : Ξ → Ω) (hReverse : MeasurePreserving reverse ν μ) :
    IndepFun (f ∘ reverse) (g ∘ reverse) ν := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.comp hReverse.measurable).aemeasurable
    (hg.comp hReverse.measurable).aemeasurable).mpr
  have hPair : (fun ω => ((f ∘ reverse) ω, (g ∘ reverse) ω)) =
      (fun ω => (f ω, g ω)) ∘ reverse := rfl
  rw [hPair, ← Measure.map_map (hf.prodMk hg) hReverse.measurable, hReverse.map_eq,
    ← Measure.map_map hf hReverse.measurable, ← Measure.map_map hg hReverse.measurable,
    hReverse.map_eq]
  exact hIndep.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

/-- The residual-reflection reversal used for deterministic PS queues gives
the actual state/departure independence property, once the path law has been
proved invariant under this reversal. -/
theorem quasi_reversible_of_time_reversal
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {state : Ω → S} {arrivals departures : Ω → Measure ℝ}
    (hStateMeasurable : Measurable state) (hArrivals : Measurable arrivals)
    (hCausal : IndepFun state (future ∘ arrivals) μ)
    (reverse : Ω → Ω) (hReverse : MeasurePreserving reverse μ μ)
    (flip : S → S) (hFlip : Measurable flip) (hInvolution : Function.Involutive flip)
    (hState : (fun ω => state (reverse ω)) =ᵐ[μ] fun ω => flip (state ω))
    (hSwap : departures =ᵐ[μ] fun ω => reflect (arrivals (reverse ω))) :
    QuasiReversibleAtZero state arrivals departures μ := by
  refine ⟨hCausal, ?_⟩
  have hReversed := indep_precomp_preserving hStateMeasurable (measurable_future.comp hArrivals)
    hCausal reverse hReverse
  have hTransformed := hReversed.comp hFlip measurable_reflect
  apply hTransformed.congr
  · filter_upwards [hState] with ω hω
    change flip (state (reverse ω)) = state ω
    rw [hω, hInvolution]
  · filter_upwards [hSwap] with ω hω
    change reflect (future (arrivals (reverse ω))) = past (departures ω)
    rw [hω, past_reflect]

end ButterflyQueues.PoissonDeparture
