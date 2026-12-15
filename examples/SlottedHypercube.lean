import ButterflyQueues.Applications.SlottedHypercube
open ButterflyQueues SlottedTime
noncomputable section

def hypercubeQuarterSlots : Clock := ⟨4, by decide⟩
def hypercubeHalfRouting : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
theorem hypercubeLoad : ((3 / 2 : NNReal) : ℝ) * hypercubeHalfRouting < 1 := by
  norm_num [hypercubeHalfRouting]

-- An actual constructed network with λ>1 and λp<1; no straight-load restriction.
example (edge : Hypercube.Edge 3) :
    SlottedHypercubeFifo.expectedEdge
      (SlottedHypercubeFifo.canonical 3 (3 / 2) hypercubeHalfRouting hypercubeLoad hypercubeQuarterSlots) 0 edge ≤
        ENNReal.ofReal (105 / 32 : ℝ) := by
  have h := SlottedHypercubeFifo.per_edge_bound 3 (3 / 2) hypercubeHalfRouting hypercubeLoad hypercubeQuarterSlots
    (phase := 0) (by norm_num) (by norm_num [Clock.width, hypercubeQuarterSlots]) edge
  norm_num [SlottedHypercubeBounds.edgeBound, Hypercube.edgeBound,
    hypercubeHalfRouting, hypercubeQuarterSlots, Clock.width] at h ⊢
  exact h

example (v : Hypercube.Node 3) :
    SlottedHypercubeFifo.expectedNode
      (SlottedHypercubeFifo.canonical 3 (3 / 2) hypercubeHalfRouting hypercubeLoad hypercubeQuarterSlots) 0 v ≤
        ENNReal.ofReal (315 / 32 : ℝ) := by
  have h := SlottedHypercubeFifo.per_node_bound 3 (3 / 2) hypercubeHalfRouting hypercubeLoad hypercubeQuarterSlots
    (phase := 0) (by norm_num) (by norm_num [Clock.width, hypercubeQuarterSlots]) v
  norm_num [SlottedHypercubeBounds.nodeBound, SlottedHypercubeBounds.edgeBound, Hypercube.edgeBound,
    hypercubeHalfRouting, hypercubeQuarterSlots, Clock.width] at h ⊢
  exact h

-- Zero traffic and all-local routing use their actual driving-law constructions.
example (d : ℕ) (p : unitInterval) (c : Clock) (edge : Hypercube.Edge d) :
    SlottedHypercubeFifo.expectedEdge (SlottedHypercubeFifo.canonical d 0 p (by simp) c) 0 edge ≤ 0 := by
  simpa using SlottedHypercubeFifo.per_edge_bound d 0 p (by simp) c (phase := 0)
    le_rfl c.width_pos edge

example (d : ℕ) (c : Clock) (edge : Hypercube.Edge d) :
    SlottedHypercubeFifo.expectedEdge (SlottedHypercubeFifo.canonical d 5 0 (by norm_num) c) 0 edge ≤ 0 := by
  simpa using SlottedHypercubeFifo.per_edge_bound d 5 0 (by norm_num) c (phase := 0)
    le_rfl c.width_pos edge

example (edge : Hypercube.Edge 3) :
    SlottedHypercubeFifo.expectedEdge
      (SlottedHypercubeFifo.canonical 3 (1 / 2) 1 (by norm_num) hypercubeQuarterSlots) 0 edge ≤
        ENNReal.ofReal (19 / 16 : ℝ) := by
  have h := SlottedHypercubeFifo.per_edge_bound 3 (1 / 2) 1 (by norm_num) hypercubeQuarterSlots
    (phase := 0) le_rfl (by norm_num [Clock.width, hypercubeQuarterSlots]) edge
  norm_num [SlottedHypercubeBounds.edgeBound, Hypercube.edgeBound, Clock.width, hypercubeQuarterSlots] at h ⊢
  exact h

example (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1)
    (c : Clock) (v : Hypercube.Node 0) :
    SlottedHypercubeFifo.expectedNode (SlottedHypercubeFifo.canonical 0 rate p hLoad c) 0 v = 0 := by
  simp [SlottedHypercubeFifo.expectedNode, SlottedHypercubeFifo.nodePopulation]

example (v : Hypercube.Node 3) :
    SlottedHypercubeFifo.phaseAverage hypercubeQuarterSlots (fun phase => SlottedHypercubeFifo.expectedNode
      (SlottedHypercubeFifo.canonical 3 (3 / 2) hypercubeHalfRouting hypercubeLoad hypercubeQuarterSlots) phase v) ≤
        ENNReal.ofReal (SlottedHypercubeBounds.nodeBound 3 (3 / 2) hypercubeHalfRouting hypercubeQuarterSlots) :=
  SlottedHypercubeFifo.phase_average_per_node_bound _ _ _ _ _ _

#check SlottedHypercubeFifo.certified_per_edge_bound
#check SlottedHypercubeFifo.input_and_routing_law
#check SlottedHypercubeFifo.driving_sources_eq_records
#check SlottedHypercubeFifo.real_per_edge_bound
#check SlottedHypercubeFifo.real_per_node_bound
