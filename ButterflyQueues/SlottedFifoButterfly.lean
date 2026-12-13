module
public import ButterflyQueues.SlottedButterflyBound
public import ButterflyQueues.SlottedBoundaryRecords
public import ButterflyQueues.SlottedBoundaryLaw
public import ButterflyQueues.SlottedSourceProvenance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedFifoButterfly
open Butterfly SlottedTime SlottedStationaryRecords SlottedStationarity

/-- Joint slot-stationary packet records. Population includes service and,
at input queues, packets waiting for their first synchronization boundary. -/
structure System (c : Clock) (d : ℕ) where
  Sample : Type
  [space : MeasurableSpace Sample]
  measure : Measure Sample
  probability : IsProbabilityMeasure measure
  records : Sample → Arc d → Measure LittleLaw.PacketMark
  measurable_records : Measurable records
  stationary : ∀ k : ℤ, IdentDistrib
    (fun sample arc => (records sample arc).map (MarkedCampbell.translate (gridShift c k)))
    records measure measure

attribute [instance] System.space System.probability

 theorem law_of_covariance {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Ω → I → Measure LittleLaw.PacketMark) (hf : Measurable f)
    (h : ℝ) (shift : Ω → Ω) (hs : MeasurePreserving shift P P)
    (hc : ∀ sample i, f (shift sample) i = (f sample i).map (MarkedCampbell.translate h)) :
    IdentDistrib (fun sample i => (f sample i).map (MarkedCampbell.translate h)) f P P := by
  have he : (fun sample i => (f sample i).map (MarkedCampbell.translate h)) = f ∘ shift := by
    funext sample i
    exact (hc sample i).symm
  rw [he]
  refine ⟨(hf.comp hs.measurable).aemeasurable, hf.aemeasurable, ?_⟩
  rw [← Measure.map_map hf hs.measurable, hs.map_eq]

 theorem pullback_law {Ω Ξ E : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Ξ} (proj : Ω → Ξ) (hp : MeasurePreserving proj P Q)
    (f g : Ξ → E) (hf : Measurable f) (hg : Measurable g) (he : IdentDistrib f g Q Q) :
    IdentDistrib (f ∘ proj) (g ∘ proj) P P := by
  refine ⟨(hf.comp hp.measurable).aemeasurable, (hg.comp hp.measurable).aemeasurable, ?_⟩
  rw [← Measure.map_map hf hp.measurable, ← Measure.map_map hg hp.measurable, hp.map_eq]
  exact he.map_eq

variable {rate : NNReal} {p : unitInterval}

 def interior (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) : System c (k + 1) where
  Sample := (Model k hr hp hp' hLoad).Sample
  measure := (Model k hr hp hp' hLoad).measure
  probability := inferInstance
  records sample arc := SlottedStationaryRecords.records k hr hp hp' hLoad c sample arc.1 arc.2.1 arc.2.2
  measurable_records := measurable_pi_iff.mpr (fun arc => measurable_records k hr hp hp' hLoad c arc.1 arc.2.1 arc.2.2)
  stationary z := by
    let M := Model k hr hp hp' hLoad
    let R := StationaryPacketHistory.native (d := k + 1) hr hp hp' hLoad k (by omega)
    let f := fun sample : M.reference.base.Sample => fun arc : Arc (k + 1) =>
      rounded c (decide (arc.1.val = 0)) (R.events sample arc.1.val arc.2)
    have hf : Measurable f := measurable_pi_iff.mpr (fun arc =>
      (measurable_rounded c _).comp (R.measurable_events arc.1.val arc.2))
    let h := gridShift c z
    have he := law_of_covariance f hf h (M.reference.base.input.timeShift h)
      (M.reference.base.input.preserving h) (by
        intro sample arc
        dsimp only [f]
        rw [R.covariance, rounded_translate])
    have hm : Measurable (fun sample arc => (f sample arc).map (MarkedCampbell.translate h)) :=
      measurable_pi_iff.mpr (fun arc => (Measure.measurable_map _ (MarkedCampbell.measurable_translate h)).comp
        ((measurable_pi_apply arc).comp hf))
    exact pullback_law M.projection M.projection_preserving _ _ hm hf he

 def boundary (k : ℕ) (hr : 0 < rate) (active : Bool) (c : Clock) : System c (k + 1) where
  Sample := StationaryFirstMerge.Configuration (k + 1)
  measure := StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active)
  probability := StationaryFirstMerge.law_probability (k + 1) hr _
  records cfg arc := SlottedBoundaryRecords.records c active cfg arc.1.val arc.2.1 arc.2.2
  measurable_records := measurable_pi_iff.mpr (fun arc => (measurable_rounded c _).comp
    (BoundarySnapshot.measurable_events active arc.1.val arc.2.1 arc.2.2))
  stationary z := by
    let f := fun cfg : StationaryFirstMerge.Configuration (k + 1) => fun arc : Arc (k + 1) =>
      SlottedBoundaryRecords.records c active cfg arc.1.val arc.2.1 arc.2.2
    have hf : Measurable f := measurable_pi_iff.mpr (fun arc => (measurable_rounded c _).comp
      (BoundarySnapshot.measurable_events active arc.1.val arc.2.1 arc.2.2))
    exact law_of_covariance f hf _ (StationaryFirstMerge.moveOrigin (-(gridShift c z)))
      (StationaryFirstMerge.moveOrigin_preserving (k + 1) hr _ _) (by
        intro cfg arc
        dsimp only [f, SlottedBoundaryRecords.records]
        rw [BoundarySnapshot.events_translate, rounded_translate])

 def zero (d : ℕ) (p : unitInterval) (c : Clock) : System c d where
  Sample := Fin d → TailCoupling.Marks d
  measure := RatedButterfly.routingLaw d p
  probability := inferInstance
  records _ _ := 0
  measurable_records := measurable_const
  stationary _ := by
    simpa only [Measure.map_zero] using
      (IdentDistrib.refl (μ := RatedButterfly.routingLaw d p)
        (measurable_const.aemeasurable : AEMeasurable (fun _ : Fin d → TailCoupling.Marks d => fun _ : Arc d => (0 : Measure LittleLaw.PacketMark)) _))

/-- The driving law is stored with its record process, so dependent branch
selection cannot accidentally attach a law from a different construction. -/
structure DrivenSystem (c : Clock) (d : ℕ) (rate : NNReal) (p : unitInterval) [NeZero d] where
  system : System c d
  driving : system.Sample → (Address d → Measure ℝ) × (Fin d → TailCoupling.Marks d)
  joint_law : MeasurePreserving driving system.measure
    ((Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)).prod (RatedButterfly.routingLaw d p))
  sources_eq : ∀ sample v, (driving sample).1 v =
    (system.records sample (0, (v, false))).map Prod.fst + (system.records sample (0, (v, true))).map Prod.fst

 def interiorDriven (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) : DrivenSystem c (k + 1) rate p where
  system := interior k hr hp hp' hLoad c
  driving sample := ((fun v =>
    (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v false).map Prod.fst +
    (SlottedStationaryRecords.records k hr hp hp' hLoad c sample 0 v true).map Prod.fst),
    (NestedRoutingCoordinates.flatten (NativeFifoHistory.Sources (k + 1)) (Address (k + 1)) (k + 1)
      (SlottedRoutingLaw.rawHistory hr hp hp' hLoad k (by omega) sample)).2)
  joint_law := SlottedSourceProvenance.native_input_and_routing_law hr hp hp' hLoad k c
  sources_eq _ _ := rfl

 def boundaryDriven (k : ℕ) (hr : 0 < rate) (active : Bool) (c : Clock) :
    DrivenSystem c (k + 1) rate (BoundaryInputs.routingParameter active) where
  system := boundary k hr active c
  driving cfg := ((fun v => (SlottedBoundaryRecords.records c active cfg 0 v false).map Prod.fst +
    (SlottedBoundaryRecords.records c active cfg 0 v true).map Prod.fst), SlottedBoundaryLaw.constantRouting (k + 1) active)
  joint_law := SlottedBoundaryLaw.input_and_routing_law hr active c
  sources_eq _ _ := rfl

 def zeroDriven (k : ℕ) (p : unitInterval) (c : Clock) : DrivenSystem c (k + 1) 0 p where
  system := zero (k + 1) p c
  driving marks := (fun _ => 0, marks)
  joint_law := SlottedBoundaryLaw.zero_input_and_routing_law (k + 1) p
  sources_eq _ _ := by simp [zero]

 def canonicalDriven (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) : DrivenSystem c (k + 1) rate p := by
  classical
  by_cases hz : rate = 0
  · subst rate
    exact zeroDriven k p c
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hz
    by_cases hp0 : p = 0
    · subst p
      exact boundaryDriven k hr false c
    · by_cases hp1 : p = 1
      · subst p
        exact boundaryDriven k hr true c
      · have hp : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (by intro h; exact hp0 (Subtype.ext h.symm))
        have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 (by intro h; exact hp1 (Subtype.ext h))
        exact interiorDriven k hr hp hp' hLoad c

 def canonical (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) : System c (k + 1) :=
  (canonicalDriven k rate p hLoad c).system
 def population {d : ℕ} {c : Clock} (M : System c d) (t : ℝ) (j : Fin d) (v : Address d) (sample : M.Sample) : ENNReal :=
  StationaryPacketHistory.population (M.records sample (j, (v, false))) t +
  StationaryPacketHistory.population (M.records sample (j, (v, true))) t

 def expected {d : ℕ} {c : Clock} (M : System c d) (t : ℝ) (j : Fin d) (v : Address d) : ENNReal :=
  ∫⁻ sample, population M t j v sample ∂M.measure

 theorem expected_interior (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) (t : ℝ)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (interior k hr hp hp' hLoad c) t j v = SlottedStationaryRecords.expected k hr hp hp' hLoad c t j v := rfl

 theorem expected_boundary (k : ℕ) (hr : 0 < rate) (active : Bool) (c : Clock) (t : ℝ)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (boundary k hr active c) t j v = SlottedBoundaryRecords.expected (k + 1) rate c active t j.val v := by
  cases active
  · rfl
  · apply lintegral_congr
    intro cfg
    exact add_comm _ _

 theorem expected_zero (d : ℕ) (p : unitInterval) (c : Clock) (t : ℝ) (j : Fin d) (v : Address d) :
    expected (zero d p c) t j v = 0 := by
  simp [expected, population, zero, StationaryPacketHistory.population]

 theorem boundary_bound (k : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (boundary k hr active c) phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate (BoundaryInputs.routingParameter active) + 3 * (rate : ℝ) * c.width / 2) := by
  rw [expected_boundary]
  have hb : 0 ≤ (rate : ℝ) / (1 - (rate : ℝ)) := div_nonneg rate.property (sub_pos.mpr hRate).le
  have he : 0 ≤ (rate : ℝ) * c.width := mul_nonneg rate.property c.width_pos.le
  have hNum : CanonicalFifoButterfly.bound rate (BoundaryInputs.routingParameter active) =
      (rate : ℝ) / (1 - (rate : ℝ)) := by cases active <;> simp [CanonicalFifoButterfly.bound, BoundaryInputs.routingParameter]
  calc
    _ ≤ ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) +
        (rate : ENNReal) * ENNReal.ofReal c.width := SlottedBoundaryRecords.queue_size_bound k hr hRate c active hPhase hPhase' j v
    _ = ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ)) + (rate : ℝ) * c.width) := by
      have hm : ENNReal.ofReal ((rate : ℝ) * c.width) = (rate : ENNReal) * ENNReal.ofReal c.width :=
        (ENNReal.ofReal_mul rate.property).trans (congrArg (fun x : ENNReal => x * ENNReal.ofReal c.width) ENNReal.ofReal_coe_nnreal)
      exact (congrArg (fun x : ENNReal => ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) + x) hm.symm).trans
        (ENNReal.ofReal_add hb he).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [hNum]; linarith)

/-- The paper's stationary slotted-time bound, including zero source rate
and both deterministic-routing endpoints. No stochastic comparison premises
remain. The process is invariant under whole-slot translations. -/
theorem queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (canonical k rate p hLoad c) phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    simp [canonical, canonicalDriven, zeroDriven, expected_zero]
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hz
    by_cases hp0 : p = 0
    · subst p
      simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_left rfl, boundaryDriven]
      exact boundary_bound k hr (by simpa using hLoad) false c hPhase hPhase' j v
    · by_cases hp1 : p = 1
      · subst p
        simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_right hp0, dite_eq_left rfl, boundaryDriven]
        exact boundary_bound k hr (by simpa using hLoad) true c hPhase hPhase' j v
      · simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_right hp0, dite_eq_right hp1, interiorDriven]
        exact SlottedButterflyBound.queue_size_bound k _ _ _ hLoad c hPhase hPhase' j v
/-- Original independent Poisson sources and retained full routing array. -/
def drivingObservation (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) :=
  (canonicalDriven k rate p hLoad c).driving

 theorem input_and_routing_law (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock) :
    MeasurePreserving (drivingObservation k rate p hLoad c) (canonical k rate p hLoad c).measure
      ((Measure.infinitePi (fun _ : Address (k + 1) => EquilibriumExponential.sourceLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) :=
  (canonicalDriven k rate p hLoad c).joint_law

 theorem driving_sources_eq_records (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (c : Clock)
    (sample : (canonical k rate p hLoad c).Sample) (v : Address (k + 1)) :
    (drivingObservation k rate p hLoad c sample).1 v =
      ((canonical k rate p hLoad c).records sample (0, (v, false))).map Prod.fst +
      ((canonical k rate p hLoad c).records sample (0, (v, true))).map Prod.fst :=
  (canonicalDriven k rate p hLoad c).sources_eq sample v
 theorem measurable_population {d : ℕ} {c : Clock} (M : System c d) (t : ℝ) (j : Fin d) (v : Address d) :
    Measurable (population M t j v) :=
  ((StationaryPacketHistory.measurable_population t).comp ((measurable_pi_apply (j, (v, false))).comp M.measurable_records)).add
    ((StationaryPacketHistory.measurable_population t).comp ((measurable_pi_apply (j, (v, true))).comp M.measurable_records))

 theorem integrable_population (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    Integrable (fun sample => (population (canonical k rate p hLoad c) phase j v sample).toReal)
      (canonical k rate p hLoad c).measure :=
  integrable_toReal_of_lintegral_ne_top (measurable_population _ phase j v).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (queue_size_bound k rate p hLoad c hPhase hPhase' j v))

 theorem real_queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    (∫ sample, (population (canonical k rate p hLoad c) phase j v sample).toReal
      ∂(canonical k rate p hLoad c).measure) ≤
      CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2 := by
  have hb := queue_size_bound k rate p hLoad c hPhase hPhase' j v
  have hm := measurable_population (canonical k rate p hLoad c) phase j v
  have hFinite := ae_lt_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  rw [integral_toReal hm.aemeasurable hFinite]
  apply ENNReal.toReal_le_of_le_ofReal _ hb
  exact add_nonneg (CanonicalFifoButterfly.bound_nonneg rate p hLoad)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) rate.property) c.width_pos.le) (by norm_num))

/-- A single public certificate contains both the actual joint input/routing
law and the unconditional queue bound for that very construction. -/
theorem certified_queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    MeasurePreserving (drivingObservation k rate p hLoad c) (canonical k rate p hLoad c).measure
      ((Measure.infinitePi (fun _ : Address (k + 1) => EquilibriumExponential.sourceLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) ∧
    expected (canonical k rate p hLoad c) phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2) :=
  ⟨input_and_routing_law k rate p hLoad c, queue_size_bound k rate p hLoad c hPhase hPhase' j v⟩

 theorem boundary_phase_bound (k : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (boundary k hr active c) phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate (BoundaryInputs.routingParameter active) + (rate : ℝ) * c.width) := by
  rw [expected_boundary]
  have hb : 0 ≤ (rate : ℝ) / (1 - (rate : ℝ)) := div_nonneg rate.property (sub_pos.mpr hRate).le
  have he : 0 ≤ (rate : ℝ) * c.width := mul_nonneg rate.property c.width_pos.le
  have hNum : CanonicalFifoButterfly.bound rate (BoundaryInputs.routingParameter active) =
      (rate : ℝ) / (1 - (rate : ℝ)) := by cases active <;> simp [CanonicalFifoButterfly.bound, BoundaryInputs.routingParameter]
  have hm : ENNReal.ofReal ((rate : ℝ) * c.width) = (rate : ENNReal) * ENNReal.ofReal c.width :=
    (ENNReal.ofReal_mul rate.property).trans (congrArg (fun x : ENNReal => x * ENNReal.ofReal c.width) ENNReal.ofReal_coe_nnreal)
  calc
    _ ≤ ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) +
        (rate : ENNReal) * ENNReal.ofReal c.width := SlottedBoundaryRecords.queue_size_bound k hr hRate c active hPhase hPhase' j v
    _ = _ := by rw [hNum, ENNReal.ofReal_add hb he, hm]

/-- The paper's sharper downstream correction, including deterministic
routing and zero-rate endpoints. -/
theorem downstream_queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (hj : j.val ≠ 0) (v : Address (k + 1)) :
    expected (canonical k rate p hLoad c) phase j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + (rate : ℝ) * c.width) := by
  classical
  by_cases hz : rate = 0
  · subst rate
    simp [canonical, canonicalDriven, zeroDriven, expected_zero]
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hz
    by_cases hp0 : p = 0
    · subst p
      simp only [canonical, canonicalDriven, dite_eq_right hz, boundaryDriven]
      exact boundary_phase_bound k hr (by simpa using hLoad) false c hPhase hPhase' j v
    · by_cases hp1 : p = 1
      · subst p
        simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_right hp0, boundaryDriven]
        exact boundary_phase_bound k hr (by simpa using hLoad) true c hPhase hPhase' j v
      · simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_right hp0, dite_eq_right hp1, interiorDriven]
        exact SlottedButterflyBound.downstream_queue_size_bound k _ _ _ hLoad c hPhase hPhase' j hj v

/-- Expected population observed at an independent uniform clock phase.
The bound is also available separately at every fixed phase. -/
def phaseAverageExpected {d : ℕ} {c : Clock} (M : System c d) (j : Fin d) (v : Address d) : ENNReal :=
  (ENNReal.ofReal c.width)⁻¹ * ∫⁻ phase in Set.Ico 0 c.width, expected M phase j v

 theorem phase_average_queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (c : Clock) (j : Fin (k + 1)) (v : Address (k + 1)) :
    phaseAverageExpected (canonical k rate p hLoad c) j v ≤
      ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2) := by
  let B := ENNReal.ofReal (CanonicalFifoButterfly.bound rate p + 3 * (rate : ℝ) * c.width / 2)
  have hm : (∫⁻ phase in Set.Ico 0 c.width, expected (canonical k rate p hLoad c) phase j v) ≤
      ∫⁻ phase in Set.Ico (0 : ℝ) c.width, B :=
    setLIntegral_mono' measurableSet_Ico (fun phase h => queue_size_bound k rate p hLoad c h.1 h.2 j v)
  unfold phaseAverageExpected
  calc
    _ ≤ (ENNReal.ofReal c.width)⁻¹ * ∫⁻ phase in Set.Ico (0 : ℝ) c.width, B :=
      mul_le_mul le_rfl hm (by exact zero_le) (by exact zero_le)
    _ = B := by
      simp only [setLIntegral_const, Real.volume_Ico, sub_zero]
      rw [mul_comm B, ← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr c.width_pos)) ENNReal.ofReal_ne_top, one_mul]

end ButterflyQueues.SlottedFifoButterfly





