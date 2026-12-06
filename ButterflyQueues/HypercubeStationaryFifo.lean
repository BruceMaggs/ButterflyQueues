module
public import ButterflyQueues.BypassStationaryRecurrence
public import ButterflyQueues.BypassDegeneratePaths
public import ButterflyQueues.CanonicalFifoButterfly
public import ButterflyQueues.StationaryBoundaryNetwork
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.HypercubeStationaryFifo
open Butterfly Hypercube
abbrev System := CanonicalFifoButterfly.System

/-- The sources and full iid routing array are retained even when every
physical queue is empty (zero traffic, or deterministic straight routing). -/
def zeroSystem (d : ℕ) (rate : NNReal) (p : unitInterval) : System d where
  Sample := (Address d → Measure ℝ) × (Fin d → TailCoupling.Marks d)
  measure := (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)).prod
    (RatedButterfly.routingLaw d p)
  probability := by
    have := EquilibriumExponential.sourceLaw_probability rate
    infer_instance
  state _ _ _ := 0
  measurable_state _ := measurable_const
  nonnegative _ _ _ := le_rfl
  stationary _ := IdentDistrib.refl measurable_const.aemeasurable

theorem zeroSystem_sources (d : ℕ) (rate : NNReal) (p : unitInterval) :
    MeasurePreserving Prod.fst (zeroSystem d rate p).measure
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  exact measurePreserving_fst

theorem zeroSystem_routing (d : ℕ) (rate : NNReal) (p : unitInterval) :
    MeasurePreserving Prod.snd (zeroSystem d rate p).measure (RatedButterfly.routingLaw d p) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  exact measurePreserving_snd

def interior (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : System (k + 1) where
  Sample := (BypassStationaryRecurrence.ordinaryModel k hr hp hp' hLoad).base.Sample
  measure := (BypassStationaryRecurrence.ordinaryModel k hr hp hp' hLoad).base.measure
  probability := inferInstance
  state := JointStationaryNetwork.snapshot (BypassStationaryRecurrence.ordinaryModel k hr hp hp' hLoad)
  measurable_state := JointStationaryNetwork.measurable_snapshot _
  nonnegative _ _ _ := ENNReal.toReal_nonneg
  stationary := JointStationaryNetwork.snapshot_identDistrib _

theorem native_straight_zero {d : ℕ} {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) (hn : n < d) :
    ∀ (t : ℝ) (sample : (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.Sample)
      (level : ℕ) (v : Address d),
      (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.state t sample level (v, false) = 0 := by
  induction n with
  | zero =>
    intro t sample level v
    change (if level = 0 then _ else 0) = 0
    by_cases he : level = 0
    · simp only [ite_eq_left he]
      exact BypassStationaryLayer.straight_workload_zero _ _ sample t v
    · exact ite_eq_right he
  | succ n ih =>
    intro t sample level v
    change (if level = (BypassNativeFifoHistory.model hr hp hp' hLoad n (by omega)).reference.length then _ else _) = 0
    by_cases he : level = (BypassNativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference.length
    · simp only [ite_eq_left he]
      exact BypassStationaryLayer.straight_workload_zero _ _ sample t v
    · simp only [ite_eq_right he]
      exact ih (by omega) t sample.val.1 level v

theorem interior_straight_zero (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (t : ℝ)
    (sample : (interior k hr hp hp' hLoad).Sample) (stage : Fin (k + 1)) (v : Address (k + 1)) :
    (interior k hr hp hp' hLoad).state t sample (stage, (v, false)) = 0 := by
  change ((BypassNativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.state t sample stage.val (v, false)).toReal = 0
  rw [native_straight_zero]
  exact ENNReal.toReal_zero

def edgePopulation {d : ℕ} (M : System d) (edge : Edge d) (sample : M.Sample) : ENNReal :=
  (⌈M.state 0 sample (edge.2, (edge.1, true))⌉₊ : ENNReal)

def nodePopulation {d : ℕ} (M : System d) (node : Node d) (sample : M.Sample) : ENNReal :=
  ∑ bit : Fin d, edgePopulation M (node, bit) sample

def expectedEdge {d : ℕ} (M : System d) (edge : Edge d) : ENNReal :=
  ∫⁻ sample, edgePopulation M edge sample ∂M.measure

def expectedNode {d : ℕ} (M : System d) (node : Node d) : ENNReal :=
  ∫⁻ sample, nodePopulation M node sample ∂M.measure

theorem measurable_edgePopulation {d : ℕ} (M : System d) (edge : Edge d) : Measurable (edgePopulation M edge) :=
  (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
    (Nat.measurable_ceil.comp ((measurable_pi_apply (edge.2, (edge.1, true))).comp (M.measurable_state 0)))

theorem expectedEdge_zero {d : ℕ} (rate : NNReal) (p : unitInterval) (edge : Edge d) :
    expectedEdge (zeroSystem d rate p) edge = 0 := by
  simp [expectedEdge, edgePopulation, zeroSystem]

theorem expectedEdge_interior (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (edge : Edge (k + 1)) :
    expectedEdge (interior k hr hp hp' hLoad) edge ≤ ENNReal.ofReal (edgeBound rate p) :=
  BypassStationaryRecurrence.edge_bound_interior k hr hp hp' hLoad edge

theorem expectedEdge_all_diagonal (k : ℕ) {rate : NNReal} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (edge : Edge (k + 1)) :
    expectedEdge (CanonicalFifoButterfly.boundary k hr hRate true) edge ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have hh : expectedEdge (CanonicalFifoButterfly.boundary k hr hRate true) edge ≤
      CanonicalFifoButterfly.expected (CanonicalFifoButterfly.boundary k hr hRate true) edge.2 edge.1 := by
    apply lintegral_mono
    intro sample
    exact le_add_of_nonneg_left bot_le
  rw [CanonicalFifoButterfly.expected_boundary] at hh
  exact hh.trans (BoundarySwitchMean.mean_bound k hr hRate true edge.2 edge.1)

theorem all_diagonal_straight_zero (k : ℕ) {rate : NNReal} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (t : ℝ)
    (sample : (CanonicalFifoButterfly.boundary k hr hRate true).Sample)
    (stage : Fin (k + 1)) (v : Address (k + 1)) :
    (CanonicalFifoButterfly.boundary k hr hRate true).state t sample (stage, (v, false)) = 0 := by
  simp [CanonicalFifoButterfly.boundary, BoundarySnapshot.snapshot, BoundarySnapshot.events, MarkedWorkload.workload]

/-- A d-dimensional hypercube has d unit-service outgoing directed-edge
queues per node. Straight butterfly transfers have zero duration. Only
the diagonal load λp is constrained. -/
def canonical (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) : System d := by
  classical
  cases d with
  | zero => exact zeroSystem 0 rate p
  | succ k =>
    by_cases hz : rate = 0
    · exact zeroSystem (k + 1) rate p
    · have hr : 0 < rate := pos_iff_ne_zero.mpr hz
      by_cases hp0 : p = 0
      · exact zeroSystem (k + 1) rate p
      · by_cases hp1 : p = 1
        · exact CanonicalFifoButterfly.boundary k hr (by simpa [hp1] using hLoad) true
        · have hp : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (by
            intro h
            exact hp0 (Subtype.ext h.symm))
          have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 (by
            intro h
            exact hp1 (Subtype.ext h))
          exact interior k hr hp hp' hLoad

/-- Stationary population of each outgoing directed hypercube edge,
including the packet in service. All endpoint cases are included. -/
theorem per_edge_bound (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (edge : Edge d) :
    expectedEdge (canonical d rate p hLoad) edge ≤ ENNReal.ofReal (edgeBound rate p) := by
  classical
  cases d with
  | zero => exact Fin.elim0 edge.2
  | succ k =>
    unfold canonical
    split_ifs with hz hp0 hp1
    · rw [expectedEdge_zero]
      exact zero_le
    · rw [expectedEdge_zero]
      exact zero_le
    · have hh := expectedEdge_all_diagonal k (pos_iff_ne_zero.mpr hz)
        (show (rate : ℝ) < 1 by simpa [hp1] using hLoad) edge
      simpa only [hp1, edgeBound_all_diagonal] using hh
    · exact expectedEdge_interior k _ _ _ hLoad edge

/-- Stationary population at a physical hypercube node is the sum of its
d outgoing edge queues. No independence of these populations is needed. -/
theorem per_node_bound (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (node : Node d) :
    expectedNode (canonical d rate p hLoad) node ≤ ENNReal.ofReal (nodeBound d rate p) := by
  exact Hypercube.node_bound_of_edge_bounds _ (edgePopulation (canonical d rate p hLoad))
    (fun edge => (measurable_edgePopulation _ edge).aemeasurable) rate p hLoad node
      (fun bit => per_edge_bound d rate p hLoad (node, bit))

theorem real_per_edge_bound (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (edge : Edge d) :
    Integrable (fun sample => (edgePopulation (canonical d rate p hLoad) edge sample).toReal)
      (canonical d rate p hLoad).measure ∧
    (∫ sample, (edgePopulation (canonical d rate p hLoad) edge sample).toReal
      ∂(canonical d rate p hLoad).measure) ≤ edgeBound rate p := by
  have hm : AEMeasurable (edgePopulation (canonical d rate p hLoad) edge)
      (canonical d rate p hLoad).measure :=
    (measurable_edgePopulation (canonical d rate p hLoad) edge).aemeasurable
  have hb := per_edge_bound d rate p hLoad edge
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hf, ?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hf)]
  exact ENNReal.toReal_le_of_le_ofReal (edgeBound_nonneg rate p hLoad) hb

theorem real_per_node_bound (d : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * p < 1) (node : Node d) :
    Integrable (fun sample => (nodePopulation (canonical d rate p hLoad) node sample).toReal)
      (canonical d rate p hLoad).measure ∧
    (∫ sample, (nodePopulation (canonical d rate p hLoad) node sample).toReal
      ∂(canonical d rate p hLoad).measure) ≤ nodeBound d rate p := by
  exact Hypercube.real_node_bound_of_edge_bounds _ (edgePopulation (canonical d rate p hLoad))
    (fun edge => (measurable_edgePopulation _ edge).aemeasurable) rate p hLoad node
      (fun bit => per_edge_bound d rate p hLoad (node, bit))

theorem routing_zero (d : ℕ) :
    ∀ᵐ marks ∂RatedButterfly.routingLaw d 0, ∀ s v i, marks s v i = false := by
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro v
  rw [ae_all_iff]
  intro i
  have hm : ∀ᵐ b ∂bernoulliMeasure true false (0 : unitInterval), b = false := by simp
  exact ((QueueInput.coordinate_preserving (bernoulliMeasure true false (0 : unitInterval)) i).comp
    ((measurePreserving_eval_infinitePi
      (fun _ : Address d => QueueInput.inputLaw (bernoulliMeasure true false (0 : unitInterval))) v).comp
        (measurePreserving_eval_infinitePi
          (fun _ : Fin d => QueueInput.routingInputLaw (Address d) 0) s))).quasiMeasurePreserving.ae hm

/-- The empty p=0 state agrees with the actual zero-service FIFO
protocol on its original iid routing law, for every source arrival path. -/
theorem zero_routing_paths (d : ℕ) (rate : NNReal) :
    ∀ᵐ data ∂(zeroSystem d rate 0).measure, ∀ external : ExternalArrivals d, ∀ edge : Edge d, ∀ t : ℝ,
      HypercubeFifoSimulation.edgePopulation (fun s v n => data.2 s v (n : ℤ)) external edge t = 0 := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hg := (measurePreserving_snd
    (μ := Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate))).quasiMeasurePreserving.ae
      (routing_zero d)
  filter_upwards [hg] with data hdata
  intro external edge t
  exact BypassDegeneratePaths.all_straight_edge_zero _ external (fun s v n => hdata s v (n : ℤ)) edge t

end ButterflyQueues.HypercubeStationaryFifo
