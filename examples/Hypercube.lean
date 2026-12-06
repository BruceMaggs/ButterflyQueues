import ButterflyQueues.Applications.Hypercube
import Mathlib.Tactic.NormNum
open scoped NNReal
open ButterflyQueues

noncomputable section
def quarterRouting : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩

-- These parameters satisfy the NEW load condition and violate the old one.
example : (3 : ℝ) * quarterRouting < 1 := by norm_num [quarterRouting]
example : 1 < (3 : ℝ) * (1 - (quarterRouting : ℝ)) := by norm_num [quarterRouting]
example : Hypercube.edgeBound 3 quarterRouting = 3 := by
  norm_num [Hypercube.edgeBound, quarterRouting]
example : Hypercube.nodeBound 5 3 quarterRouting = 15 := by
  norm_num [Hypercube.nodeBound, Hypercube.edgeBound, quarterRouting]

example (p : unitInterval) : Hypercube.edgeBound 0 p = 0 := by simp
example (rate : NNReal) : Hypercube.edgeBound rate 0 = 0 := by simp
example (rate : NNReal) : Hypercube.edgeBound rate 1 = (rate : ℝ) / (1 - (rate : ℝ)) := by simp
example (rate : NNReal) (p : unitInterval) : Hypercube.nodeBound 0 rate p = 0 := by simp

#check BypassFifoNetwork.departures_le_first_ps
#check BypassFifoNetwork.straight_present_empty
#check BypassPSLayer.diagonal_population_mean
#check BypassPSMerges.arrivals_joint_law
-- General summation helpers are also available for other queue populations.
#check Hypercube.node_bound_of_edge_bounds
#check Hypercube.real_node_bound_of_edge_bounds

-- Concrete stationary FIFO results, with only the diagonal load condition.
#check HypercubeStationaryFifo.per_edge_bound
#check HypercubeStationaryFifo.per_node_bound
#check HypercubeStationaryFifo.real_per_edge_bound
#check HypercubeStationaryFifo.real_per_node_bound

example (d : ℕ) (edge : Hypercube.Edge d) :
    HypercubeStationaryFifo.expectedEdge
      (HypercubeStationaryFifo.canonical d 3 quarterRouting (by norm_num [quarterRouting])) edge ≤
      ENNReal.ofReal 3 := by
  simpa only [show Hypercube.edgeBound 3 quarterRouting = 3 from by
    norm_num [Hypercube.edgeBound, quarterRouting]] using
    HypercubeStationaryFifo.per_edge_bound d 3 quarterRouting (by norm_num [quarterRouting]) edge

example (d : ℕ) (node : Hypercube.Node d) :
    HypercubeStationaryFifo.expectedNode
      (HypercubeStationaryFifo.canonical d 3 quarterRouting (by norm_num [quarterRouting])) node ≤
      ENNReal.ofReal ((d : ℝ) * 3) := by
  simpa only [Hypercube.nodeBound, show Hypercube.edgeBound 3 quarterRouting = 3 from by
    norm_num [Hypercube.edgeBound, quarterRouting]] using
    HypercubeStationaryFifo.per_node_bound d 3 quarterRouting (by norm_num [quarterRouting]) node

-- At p=0 there is no restriction on the external source rate.
example (d : ℕ) (edge : Hypercube.Edge d) :
    HypercubeStationaryFifo.expectedEdge
      (HypercubeStationaryFifo.canonical d 5 0 (by norm_num)) edge = 0 := by
  apply le_antisymm _ zero_le
  simpa only [Hypercube.edgeBound_zero_routing, ENNReal.ofReal_zero] using
    HypercubeStationaryFifo.per_edge_bound d 5 0 (by norm_num) edge

example (d : ℕ) (p : unitInterval) (edge : Hypercube.Edge d) :
    HypercubeStationaryFifo.expectedEdge
      (HypercubeStationaryFifo.canonical d 0 p (by simp)) edge = 0 := by
  apply le_antisymm _ zero_le
  simpa only [Hypercube.edgeBound_zero_rate, ENNReal.ofReal_zero] using
    HypercubeStationaryFifo.per_edge_bound d 0 p (by simp) edge

example (d : ℕ) (edge : Hypercube.Edge d) :
    HypercubeStationaryFifo.expectedEdge
      (HypercubeStationaryFifo.canonical d (1 / 2) 1 (by norm_num)) edge ≤ 1 := by
  simpa only [show ENNReal.ofReal (Hypercube.edgeBound (1 / 2) 1) = 1 from by
    norm_num [Hypercube.edgeBound]] using
    HypercubeStationaryFifo.per_edge_bound d (1 / 2) 1 (by norm_num) edge

example (rate : NNReal) (p : unitInterval) (hLoad : (rate : ℝ) * p < 1) (node : Hypercube.Node 0) :
    HypercubeStationaryFifo.expectedNode (HypercubeStationaryFifo.canonical 0 rate p hLoad) node = 0 := by
  apply le_antisymm _ zero_le
  simpa only [Hypercube.nodeBound_zero_dimension, ENNReal.ofReal_zero] using
    HypercubeStationaryFifo.per_node_bound 0 rate p hLoad node
