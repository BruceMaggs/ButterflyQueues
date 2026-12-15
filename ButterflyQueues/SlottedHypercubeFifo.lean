module
public import ButterflyQueues.SlottedHypercubeInputLaw
public import ButterflyQueues.SlottedFifoButterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedHypercubeFifo
open Butterfly SlottedTime StationaryPacketHistory
abbrev System := SlottedFifoButterfly.System
abbrev DrivenSystem := SlottedFifoButterfly.DrivenSystem

def instantaneousMark (t : ℝ) : LittleLaw.PacketMark := (t, 0)
theorem measurable_instantaneousMark : Measurable instantaneousMark := measurable_id.prodMk measurable_const

/-- A network with only local transfers retains its Poisson arrivals as
zero-duration records. This also supplies the queue-free dimension-zero case. -/
def instantaneous (d : ℕ) (rate : NNReal) (p : unitInterval) (c : Clock) : System c d where
  Sample := (Address d → Measure ℝ) × (Fin d → TailCoupling.Marks d)
  measure := (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)).prod
    (RatedButterfly.routingLaw d p)
  probability := by have := EquilibriumExponential.sourceLaw_probability rate; infer_instance
  records sample arc := if arc.2.2 then 0 else (sample.1 arc.2.1).map instantaneousMark
  measurable_records := measurable_pi_iff.mpr (fun arc => by
    cases h : arc.2.2
    · exact (Measure.measurable_map _ measurable_instantaneousMark).comp ((measurable_pi_apply arc.2.1).comp measurable_fst)
    · exact measurable_const)
  stationary k := by
    have := EquilibriumExponential.sourceLaw_probability rate
    let h : ℝ := (k : ℝ) / c.slots
    let shiftSource := fun sources : Address d → Measure ℝ => fun v => BilateralRenewal.moveOrigin (-h) (sources v)
    have hSources : MeasurePreserving shiftSource
        (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate))
        (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) := by
      refine ⟨measurable_pi_iff.mpr (fun v => (BilateralRenewal.measurable_moveOrigin (-h)).comp (measurable_pi_apply v)), ?_⟩
      rw [Measure.infinitePi_map_pi _ (fun _ => BilateralRenewal.measurable_moveOrigin (-h))]
      simp_rw [(EquilibriumExponential.moveOrigin_preserving rate (-h)).map_eq]
    refine SlottedFifoButterfly.law_of_covariance
      (fun sample : (Address d → Measure ℝ) × (Fin d → TailCoupling.Marks d) => fun arc : Arc d =>
        if arc.2.2 then 0 else (sample.1 arc.2.1).map instantaneousMark)
      ?_ h (Prod.map shiftSource id)
      (hSources.prod (MeasurePreserving.id (RatedButterfly.routingLaw d p))) ?_
    · exact measurable_pi_iff.mpr (fun arc => by
        cases h : arc.2.2
        · exact (Measure.measurable_map _ measurable_instantaneousMark).comp ((measurable_pi_apply arc.2.1).comp measurable_fst)
        · exact measurable_const)
    · intro sample arc
      cases hPort : arc.2.2
      · change ((sample.1 arc.2.1).map (fun t => t - (-h))).map instantaneousMark =
          ((sample.1 arc.2.1).map instantaneousMark).map (MarkedCampbell.translate h)
        rw [Measure.map_map measurable_instantaneousMark (show Measurable (fun t : ℝ => t - (-h)) from measurable_id.sub_const _),
          Measure.map_map (MarkedCampbell.measurable_translate h) measurable_instantaneousMark]
        congr 1
        funext t
        simp [instantaneousMark, MarkedCampbell.translate, add_comm]
      · exact (Measure.map_zero _).symm

def instantaneousDriven (k : ℕ) (rate : NNReal) (c : Clock) : DrivenSystem c (k + 1) rate 0 where
  system := instantaneous (k + 1) rate 0 c
  driving := id
  joint_law := MeasurePreserving.id _
  sources_eq sample v := by
    change sample.1 v = ((sample.1 v).map instantaneousMark).map Prod.fst + (0 : Measure LittleLaw.PacketMark).map Prod.fst
    rw [Measure.map_zero, add_zero, Measure.map_map measurable_fst measurable_instantaneousMark]
    exact Measure.map_id.symm

variable {rate : NNReal} {p : unitInterval}

def interior (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) : System c (k + 1) where
  Sample := (SlottedHypercubeInterior.Model k hr hp hp' hLoad).base.Sample
  measure := (SlottedHypercubeInterior.Model k hr hp hp' hLoad).base.measure
  probability := inferInstance
  records sample arc := SlottedHypercubeInterior.records k hr hp hp' hLoad c sample arc.1.val arc.2
  measurable_records := measurable_pi_iff.mpr (fun arc =>
    (SlottedBypassPacketHistory.native c hr hp hp' hLoad k (by omega)).measurable_records arc.1.val arc.2)
  stationary z := by
    let M := SlottedHypercubeInterior.Model k hr hp hp' hLoad
    let H := SlottedBypassPacketHistory.native (d := k + 1) c hr hp hp' hLoad k (by omega)
    refine SlottedFifoButterfly.law_of_covariance
      (fun sample : M.base.Sample => fun arc : Arc (k + 1) => H.records sample arc.1.val arc.2)
      (measurable_pi_iff.mpr (fun arc => H.measurable_records arc.1.val arc.2))
      ((z : ℝ) / c.slots) (M.base.input.timeShift ((z : ℝ) / c.slots))
      (M.base.input.preserving ((z : ℝ) / c.slots)) ?_
    intro sample arc
    exact H.covariance z sample arc.1.val arc.2

def interiorDriven (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) : DrivenSystem c (k + 1) rate p where
  system := interior k hr hp hp' hLoad c
  driving := SlottedHypercubeInputLaw.driving hr hp hp' hLoad k c
  joint_law := SlottedHypercubeInputLaw.input_and_routing_law hr hp hp' hLoad k c
  sources_eq _ _ := rfl

def canonicalDriven (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) : DrivenSystem c (k + 1) rate p := by
  classical
  by_cases hz : rate = 0
  · subst rate
    exact SlottedFifoButterfly.zeroDriven k p c
  by_cases hp0 : p = 0
  · subst p
    exact instantaneousDriven k rate c
  by_cases hp1 : p = 1
  · subst p
    exact SlottedFifoButterfly.boundaryDriven k (pos_iff_ne_zero.mpr hz) true c
  exact interiorDriven k (pos_iff_ne_zero.mpr hz)
    (lt_of_le_of_ne p.property.1 (fun h => hp0 (Subtype.ext h.symm)))
    (lt_of_le_of_ne p.property.2 (fun h => hp1 (Subtype.ext h))) hLoad c

def canonical (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1) (c : Clock) : System c d :=
  match d with
  | 0 => instantaneous 0 rate p c
  | k + 1 => (canonicalDriven k rate p hLoad c).system

def edgePopulation {d : ℕ} {c : Clock} (M : System c d) (phase : ℝ) (edge : Hypercube.Edge d)
    (sample : M.Sample) : ENNReal := population (M.records sample (edge.2, edge.1, true)) phase

def nodePopulation {d : ℕ} {c : Clock} (M : System c d) (phase : ℝ) (v : Hypercube.Node d)
    (sample : M.Sample) : ENNReal := ∑ bit : Fin d, edgePopulation M phase (v, bit) sample

def expectedEdge {d : ℕ} {c : Clock} (M : System c d) (phase : ℝ) (edge : Hypercube.Edge d) : ENNReal :=
  ∫⁻ sample, edgePopulation M phase edge sample ∂M.measure

def expectedNode {d : ℕ} {c : Clock} (M : System c d) (phase : ℝ) (v : Hypercube.Node d) : ENNReal :=
  ∫⁻ sample, nodePopulation M phase v sample ∂M.measure

theorem measurable_edgePopulation {d : ℕ} {c : Clock} (M : System c d) (phase : ℝ) (edge : Hypercube.Edge d) :
    Measurable (edgePopulation M phase edge) :=
  (measurable_population phase).comp ((measurable_pi_apply (edge.2, edge.1, true)).comp M.measurable_records)

theorem expectedEdge_instantaneous (d : ℕ) (rate : NNReal) (p : unitInterval) (c : Clock)
    (phase : ℝ) (edge : Hypercube.Edge d) : expectedEdge (instantaneous d rate p c) phase edge = 0 := by
  simp [expectedEdge, edgePopulation, instantaneous, population]

theorem boundary_per_edge_bound (k : ℕ) (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (edge : Hypercube.Edge (k + 1)) :
    expectedEdge (SlottedFifoButterfly.boundary k hr true c) phase edge ≤
      ENNReal.ofReal (SlottedHypercubeBounds.edgeBound rate 1 c) := by
  have hLe : expectedEdge (SlottedFifoButterfly.boundary k hr true c) phase edge ≤
      SlottedFifoButterfly.expected (SlottedFifoButterfly.boundary k hr true c) phase edge.2 edge.1 := by
    apply lintegral_mono
    intro sample
    exact le_add_of_nonneg_left (by exact zero_le)
  apply hLe.trans
  simpa [SlottedHypercubeBounds.edgeBound, Hypercube.edgeBound, CanonicalFifoButterfly.bound,
    BoundaryInputs.routingParameter] using
    SlottedFifoButterfly.boundary_bound k hr hRate true c hPhase hPhase' edge.2 edge.1

/-- Concrete stationary slotted FIFO hypercube bound, including zero traffic,
deterministic routing and dimension zero. The only load condition is `λp<1`.
Population includes both transmission and synchronization waiting. -/
theorem per_edge_bound (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (edge : Hypercube.Edge d) :
    expectedEdge (canonical d rate p hLoad c) phase edge ≤
      ENNReal.ofReal (SlottedHypercubeBounds.edgeBound rate p c) := by
  classical
  cases d with
  | zero => exact Fin.elim0 edge.2
  | succ k =>
    by_cases hz : rate = 0
    · subst rate
      have hc : canonical (k + 1) 0 p hLoad c = SlottedFifoButterfly.zero (k + 1) p c := by
        change (canonicalDriven k 0 p hLoad c).system = _
        unfold canonicalDriven
        rw [dite_eq_left rfl]
        rfl
      rw [hc]
      simp [SlottedFifoButterfly.zero, expectedEdge, edgePopulation, population, SlottedHypercubeBounds.edgeBound]
    have hr : 0 < rate := pos_iff_ne_zero.mpr hz
    by_cases hp0 : p = 0
    · subst p
      have hc : canonical (k + 1) rate 0 hLoad c = instantaneous (k + 1) rate 0 c := by
        change (canonicalDriven k rate 0 hLoad c).system = _
        unfold canonicalDriven
        rw [dite_eq_right hz, dite_eq_left rfl]
        rfl
      rw [hc]
      rw [expectedEdge_instantaneous, SlottedHypercubeBounds.edgeBound_zero_routing]
      exact zero_le
    by_cases hp1 : p = 1
    · subst p
      simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_right hp0,
        SlottedFifoButterfly.boundaryDriven]
      exact boundary_per_edge_bound k hr (by simpa using hLoad) c hPhase hPhase' edge
    · simp only [canonical, canonicalDriven, dite_eq_right hz, dite_eq_right hp0,
        dite_eq_right hp1, interiorDriven]
      have hb := SlottedHypercubeInterior.per_edge_bound k hr
        (lt_of_le_of_ne p.property.1 (fun h => hp0 (Subtype.ext h.symm)))
        (lt_of_le_of_ne p.property.2 (fun h => hp1 (Subtype.ext h))) hLoad c hPhase hPhase' edge
      apply hb.trans
      apply ENNReal.ofReal_le_ofReal
      have ht : 0 ≤ ((rate : ℝ) * p) * c.width := mul_nonneg (mul_nonneg rate.coe_nonneg p.property.1) c.width_pos.le
      dsimp [SlottedHypercubeBounds.edgeBound]
      nlinarith

/-- A node has exactly `d` outgoing directed-edge queues. Independence is
unnecessary when summing their stationary expected populations. -/
theorem per_node_bound (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (v : Hypercube.Node d) :
    expectedNode (canonical d rate p hLoad c) phase v ≤
      ENNReal.ofReal (SlottedHypercubeBounds.nodeBound d rate p c) :=
  SlottedHypercubeBounds.per_node_of_edge_bounds _ _
    (fun edge => (measurable_edgePopulation _ phase edge).aemeasurable) rate p c v
    (fun bit => per_edge_bound d rate p hLoad c hPhase hPhase' (v, bit))

def drivingObservation (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1) (c : Clock) :
    (canonical d rate p hLoad c).Sample →
      (Address d → Measure ℝ) × (Fin d → TailCoupling.Marks d) :=
  match d with
  | 0 => id
  | k + 1 => (canonicalDriven k rate p hLoad c).driving

theorem input_and_routing_law (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1) (c : Clock) :
    MeasurePreserving (drivingObservation d rate p hLoad c) (canonical d rate p hLoad c).measure
      ((Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)).prod
        (RatedButterfly.routingLaw d p)) := by
  cases d
  · exact MeasurePreserving.id _
  · exact (canonicalDriven _ rate p hLoad c).joint_law

theorem driving_sources_eq_records (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) (sample : (canonical (k + 1) rate p hLoad c).Sample) (v : Address (k + 1)) :
    (drivingObservation (k + 1) rate p hLoad c sample).1 v =
      ((canonical (k + 1) rate p hLoad c).records sample (0, v, false)).map Prod.fst +
        ((canonical (k + 1) rate p hLoad c).records sample (0, v, true)).map Prod.fst :=
  (canonicalDriven k rate p hLoad c).sources_eq sample v

theorem certified_per_edge_bound (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (edge : Hypercube.Edge d) :
    MeasurePreserving (drivingObservation d rate p hLoad c) (canonical d rate p hLoad c).measure
      ((Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)).prod (RatedButterfly.routingLaw d p)) ∧
    expectedEdge (canonical d rate p hLoad c) phase edge ≤ ENNReal.ofReal (SlottedHypercubeBounds.edgeBound rate p c) :=
  ⟨input_and_routing_law d rate p hLoad c, per_edge_bound d rate p hLoad c hPhase hPhase' edge⟩

theorem real_per_edge_bound (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (edge : Hypercube.Edge d) :
    Integrable (fun sample => (edgePopulation (canonical d rate p hLoad c) phase edge sample).toReal)
      (canonical d rate p hLoad c).measure ∧
    (∫ sample, (edgePopulation (canonical d rate p hLoad c) phase edge sample).toReal
      ∂(canonical d rate p hLoad c).measure) ≤ SlottedHypercubeBounds.edgeBound rate p c :=
  SlottedHypercubeBounds.real_per_edge_of_bound _ _
    (fun edge => (measurable_edgePopulation _ phase edge).aemeasurable) rate p c hLoad edge
    (per_edge_bound d rate p hLoad c hPhase hPhase' edge)

theorem real_per_node_bound (d : ℕ) (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (v : Hypercube.Node d) :
    Integrable (fun sample => (nodePopulation (canonical d rate p hLoad c) phase v sample).toReal)
      (canonical d rate p hLoad c).measure ∧
    (∫ sample, (nodePopulation (canonical d rate p hLoad c) phase v sample).toReal
      ∂(canonical d rate p hLoad c).measure) ≤ SlottedHypercubeBounds.nodeBound d rate p c :=
  SlottedHypercubeBounds.real_per_node_of_edge_bounds _ _
    (fun edge => (measurable_edgePopulation _ phase edge).aemeasurable) rate p c hLoad v
    (fun bit => per_edge_bound d rate p hLoad c hPhase hPhase' (v, bit))

def phaseAverage (c : Clock) (f : ℝ → ENNReal) : ENNReal :=
  (ENNReal.ofReal c.width)⁻¹ * ∫⁻ phase in Set.Ico 0 c.width, f phase

theorem phaseAverage_le (c : Clock) (f : ℝ → ENNReal) (B : ENNReal)
    (hf : ∀ phase, 0 ≤ phase → phase < c.width → f phase ≤ B) : phaseAverage c f ≤ B := by
  have hi : (∫⁻ phase in Set.Ico 0 c.width, f phase) ≤ ∫⁻ phase in Set.Ico (0 : ℝ) c.width, B :=
    setLIntegral_mono' measurableSet_Ico (fun phase hp => hf phase hp.1 hp.2)
  unfold phaseAverage
  calc
    _ ≤ (ENNReal.ofReal c.width)⁻¹ * ∫⁻ phase in Set.Ico (0 : ℝ) c.width, B :=
      mul_le_mul le_rfl hi (by exact zero_le) (by exact zero_le)
    _ = B := by
      simp only [setLIntegral_const, Real.volume_Ico, sub_zero]
      rw [mul_comm B, ← mul_assoc, ENNReal.inv_mul_cancel
        (ne_of_gt (ENNReal.ofReal_pos.mpr c.width_pos)) ENNReal.ofReal_ne_top, one_mul]

theorem phase_average_per_edge_bound (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) (edge : Hypercube.Edge d) :
    phaseAverage c (fun phase => expectedEdge (canonical d rate p hLoad c) phase edge) ≤
      ENNReal.ofReal (SlottedHypercubeBounds.edgeBound rate p c) :=
  phaseAverage_le c _ _ (fun _ hp hp' => per_edge_bound d rate p hLoad c hp hp' edge)

theorem phase_average_per_node_bound (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (c : Clock) (v : Hypercube.Node d) :
    phaseAverage c (fun phase => expectedNode (canonical d rate p hLoad c) phase v) ≤
      ENNReal.ofReal (SlottedHypercubeBounds.nodeBound d rate p c) :=
  phaseAverage_le c _ _ (fun _ hp hp' => per_node_bound d rate p hLoad c hp hp' v)

end ButterflyQueues.SlottedHypercubeFifo
