module
public import ButterflyQueues.BoundaryFifoFamily

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal

namespace ButterflyQueues.StationaryBoundaryNetwork
open Butterfly CanonicalStationaryFamily

abbrev Configuration (dimension : ℕ) := StationaryLayerClosure.Configuration dimension

structure StationaryLaw (dimension : ℕ) where
  measure : Measure (Configuration dimension)
  probability : IsProbabilityMeasure measure
  stationary : ∀ h : ℝ, measure.map (StationaryLayerClosure.translate h) = measure

attribute [instance] StationaryLaw.probability

variable {dimension : ℕ} {rate : ℝ≥0}

noncomputable def pack (active : Bool) (family : BoundaryFifoFamily.ActiveFamily dimension rate)
    (ω : family.Sample) : Configuration dimension := fun address port =>
  if port = active then TwoSidedMerge.countingMeasure (family.stream ω address) else 0

theorem measurable_pack (active : Bool) (family : BoundaryFifoFamily.ActiveFamily dimension rate) :
    Measurable (pack active family) := by
  apply measurable_pi_iff.mpr
  intro address
  apply measurable_pi_iff.mpr
  intro port
  by_cases h : port = active
  · simpa only [pack, ite_eq_left h] using
      TwoSidedMerge.measurable_countingMeasure (fun ω => family.stream ω address)
        (family.measurable_time address)
  · simpa only [pack, ite_eq_right h] using
      (measurable_const : Measurable (fun _ : family.Sample => (0 : Measure ℝ)))

theorem pack_covariance (active : Bool) (family : BoundaryFifoFamily.ActiveFamily dimension rate)
    (h : ℝ) (ω : family.Sample) :
    pack active family (family.shift h ω) = StationaryLayerClosure.translate h (pack active family
      ω) := by
  funext address port
  have hMap : Measurable (fun t : ℝ => t + h) := measurable_id.add measurable_const
  by_cases hPort : port = active
  · simp only [pack, hPort, ↓reduceIte, StationaryLayerClosure.translate]
    change Measure.sum (fun i => Measure.dirac ((family.stream (family.shift h ω) address).time i))
      = _
    change _ = (Measure.sum (fun i => Measure.dirac ((family.stream ω address).time i))).map (fun t
      => t + h)
    rw [Measure.map_sum hMap.aemeasurable]
    simp only [Measure.map_dirac' hMap]
    trans Measure.sum (fun i => Measure.dirac
      ((family.stream ω address).time (i + family.offset h ω address) + h))
    · apply congrArg Measure.sum
      funext i
      rw [family.covariance]
    · exact Measure.sum_comp_equiv (OrderIso.addRight (family.offset h ω address)).toEquiv
        (fun i => Measure.dirac ((family.stream ω address).time i + h))
  · simp [pack, hPort, StationaryLayerClosure.translate]

noncomputable def ofActiveFamily (active : Bool)
    (family : BoundaryFifoFamily.ActiveFamily dimension rate) : StationaryLaw dimension where
  measure := family.measure.map (pack active family)
  probability := by infer_instance
  stationary h := by
    rw [Measure.map_map (StationaryLayerClosure.measurable_translate h) (measurable_pack active
      family)]
    have hFunction : StationaryLayerClosure.translate h ∘ pack active family =
        pack active family ∘ family.shift h :=
      funext (fun ω => (pack_covariance active family h ω).symm)
    rw [hFunction, ← Measure.map_map (measurable_pack active family) (family.preserving
      h).measurable,
      (family.preserving h).map_eq]

theorem inactive_port_law (active : Bool)
    (family : BoundaryFifoFamily.ActiveFamily dimension rate) (address : Address dimension) :
    (ofActiveFamily active family).measure.map (fun configuration => configuration address
      (!active)) =
      Measure.dirac (0 : Measure ℝ) := by
  change (family.measure.map (pack active family)).map (fun configuration => configuration address
    (!active)) = _
  have hEval : Measurable (fun configuration : Configuration dimension => configuration address
    (!active)) :=
    (measurable_pi_apply (!active)).comp (measurable_pi_apply address)
  rw [Measure.map_map hEval
    (measurable_pack active family)]
  have hFunction : (fun configuration : Configuration dimension => configuration address (!active))
    ∘
      pack active family = fun _ => (0 : Measure ℝ) := by
    funext ω
    cases active <;> simp [pack]
  rw [hFunction]
  simp

noncomputable def empty (dimension : ℕ) : StationaryLaw dimension where
  measure := Measure.dirac (fun _ _ => (0 : Measure ℝ))
  probability := by infer_instance
  stationary h := by
    rw [Measure.map_dirac' (StationaryLayerClosure.measurable_translate h)]
    congr 1
    funext address port
    simp [StationaryLayerClosure.translate]

noncomputable def endpoint (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (level : Fin dimension) : StationaryLaw dimension :=
  ofActiveFamily active (BoundaryFifoFamily.serviceFamily dimension hr hRate active level)

/-- Every parameter case in the original load condition has a constructed
stationary output law, including empty sources and empty output ports. -/
noncomputable def network (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (level : Fin dimension) :
    StationaryLaw dimension := by
  classical
  by_cases hZero : rate = 0
  · exact empty dimension
  have hr : 0 < rate := pos_iff_ne_zero.mpr hZero
  by_cases hp0 : p = 0
  · have hRate : (rate : ℝ) < 1 := by simpa [hp0] using hLoad
    exact endpoint dimension hr hRate false level
  by_cases hp1 : p = 1
  · have hRate : (rate : ℝ) < 1 := by simpa [hp1] using hLoad
    exact endpoint dimension hr hRate true level
  have hp : 0 < (p : ℝ) := by
    by_contra h
    apply hp0
    apply Subtype.ext
    have hNN := p.property.1
    change (p : ℝ) = 0
    linarith
  have hp' : (p : ℝ) < 1 := by
    by_contra h
    apply hp1
    apply Subtype.ext
    have hNN := p.property.2
    change (p : ℝ) = 1
    linarith
  let layer := ConcreteInitialLayer.serviceLayer dimension hr p hp hp' hLoad level
  exact
    { measure := StationaryLayerClosure.outputLaw layer
      probability := StationaryLayerClosure.outputLaw_probability layer
      stationary := StationaryLayerClosure.outputLaw_stationary layer }

theorem network_stationary (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (level : Fin dimension) (h : ℝ) :
    (network dimension rate p hLoad level).measure.map (StationaryLayerClosure.translate h) =
      (network dimension rate p hLoad level).measure :=
  (network dimension rate p hLoad level).stationary h

theorem network_zero (dimension : ℕ) (p : unitInterval)
    (hLoad : (0 : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (level : Fin dimension) :
    network dimension 0 p hLoad level = empty dimension := by
  simp [network]

theorem network_p_zero (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (hLoad : (rate : ℝ) * max ((0 : unitInterval) : ℝ) (1 - ((0 : unitInterval) : ℝ)) < 1)
    (level : Fin dimension) :
    network dimension rate 0 hLoad level = endpoint dimension hr hRate false level := by
  simp [network, ne_of_gt hr]

theorem network_p_one (dimension : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (hLoad : (rate : ℝ) * max ((1 : unitInterval) : ℝ) (1 - ((1 : unitInterval) : ℝ)) < 1)
    (level : Fin dimension) :
    network dimension rate 1 hLoad level = endpoint dimension hr hRate true level := by
  simp [network, ne_of_gt hr]

theorem zero_source_empty : EquilibriumExponential.sourceLaw 0 = Measure.dirac (0 : Measure ℝ) := by
  simp [EquilibriumExponential.sourceLaw]

theorem zero_sources_empty (ι : Type*) :
    StationarySources.law ι 0 = Measure.dirac (fun _ : ι => (0 : Measure ℝ)) := by
  unfold StationarySources.law
  simp only [zero_source_empty]
  exact Measure.infinitePi_dirac _

theorem critical_endpoint_excluded (active : Bool) :
    ¬((1 : ℝ≥0) : ℝ) * max (BoundaryInputs.routingParameter active : ℝ)
      (1 - (BoundaryInputs.routingParameter active : ℝ)) < 1 := by
  rw [BoundaryInputs.load_iff]
  norm_num

theorem endpoint_bound_formula (rate : ℝ≥0) (active : Bool) :
    (rate : ℝ) * (BoundaryInputs.routingParameter active : ℝ) /
        (1 - (rate : ℝ) * (BoundaryInputs.routingParameter active : ℝ)) +
      (rate : ℝ) * (1 - (BoundaryInputs.routingParameter active : ℝ)) /
        (1 - (rate : ℝ) * (1 - (BoundaryInputs.routingParameter active : ℝ))) =
      (rate : ℝ) / (1 - (rate : ℝ)) := by
  cases active <;> simp [BoundaryInputs.routingParameter]

theorem empty_coordinate_law (dimension : ℕ) (address : Address dimension) (port : Bool) :
    (empty dimension).measure.map (fun configuration => configuration address port) =
      Measure.dirac (0 : Measure ℝ) := by
  change (Measure.dirac (fun _ _ => (0 : Measure ℝ))).map _ = _
  have hEval : Measurable (fun configuration : Configuration dimension => configuration address
    port) :=
    (measurable_pi_apply port).comp (measurable_pi_apply address)
  rw [Measure.map_dirac' hEval]

theorem zero_bound (p : unitInterval) :
    (0 : ℝ) * p / (1 - 0 * p) + 0 * (1 - p) / (1 - 0 * (1 - p)) = 0 := by simp

def emptyPackets : ℤ → (Unit ⊕ LittleLaw.PacketMark) := fun _ => Sum.inl ()

theorem empty_population (time : ℝ) :
    LittleLaw.packetSum (LittleLaw.presentAt time) emptyPackets = 0 := by
  simp [LittleLaw.packetSum, emptyPackets]

theorem empty_expected_population (time : ℝ) :
    (∫⁻ _ : Unit, LittleLaw.packetSum (LittleLaw.presentAt time) emptyPackets ∂Measure.dirac ()) =
      0 := by
  simp [empty_population]

end ButterflyQueues.StationaryBoundaryNetwork
