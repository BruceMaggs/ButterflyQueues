module
public import ButterflyQueues.BypassFirstLevelConversion
public import ButterflyQueues.HypercubeQueueBounds
set_option linter.style.header false
@[expose] public section
open scoped ENNReal BigOperators
noncomputable section

namespace ButterflyQueues.HypercubeFifoSimulation
open Butterfly Hypercube

/-! Physical queue accounting for the finite-start simulation. Each hypercube
node simulates one butterfly row. The stage bit identifies the outgoing
physical edge, whose server can operate concurrently with other edge servers.
These definitions do not yet provide the stationary FIFO probability law. -/

def edgePopulation {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (edge : Edge d) (time : ℝ) : ENNReal :=
  (BypassFifoNetwork.present marks external (edge.2, edge.1, true) time).encard

def nodePopulation {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (node : Node d) (time : ℝ) : ENNReal :=
  ∑ bit : Fin d, edgePopulation marks external (node, bit) time

/-- The population of a physical node is exactly the sum of the diagonal
queue populations of its simulated row, with no extra terminal queue. -/
theorem node_eq_row {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (node : Node d) (time : ℝ) :
    nodePopulation marks external node time = ∑ stage : Fin d,
      ((BypassFifoNetwork.present marks external (stage, node, true) time).encard : ENNReal) := rfl

theorem straight_population_zero {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hOrder : ∀ address, Monotone (external address))
    (hNonneg : ∀ address n, 0 ≤ external address n)
    (stage : Fin d) (node : Node d) (time : ℝ) :
    (BypassFifoNetwork.present marks external (stage, node, false) time).encard = 0 := by
  rw [BypassFifoNetwork.straight_present_empty marks external hOrder hNonneg]
  exact Set.encard_empty

theorem zero_dimension_population (marks : Routing 0) (external : ExternalArrivals 0)
    (node : Node 0) (time : ℝ) : nodePopulation marks external node time = 0 := by
  simp [nodePopulation]

end ButterflyQueues.HypercubeFifoSimulation
