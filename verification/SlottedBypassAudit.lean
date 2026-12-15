import ButterflyQueues.Queueing.SlottedBypass
import Lean
open Lean Elab Command

elab "#check_slotted_bypass_axioms " target:ident : command => do
  let declaration := target.getId
  let _ ← getConstInfo declaration
  let axioms ← collectAxioms declaration
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for axiomName in axioms do
    unless allowed.contains axiomName do
      throwError m!"Unexpected axiom in {declaration}: {axiomName}"
  logInfo m!"'{declaration}' depends on axioms: {axioms.toList}"

#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.upper_of_aligned
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.waiting_for_slot_iff
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.presence_split
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.round_network
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.physical_straight
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.straight_present_empty
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.physical_batch_coupling
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.diagonal_departures
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassRounding.diagonal_latency
#check_slotted_bypass_axioms ButterflyQueues.SlottedBypassPopulation.mean_population_le
#check_slotted_bypass_axioms ButterflyQueues.SlottedHypercubeBounds.per_edge_of_stationary_coupling
#check_slotted_bypass_axioms ButterflyQueues.SlottedHypercubeBounds.per_edge_of_decomposition
#check_slotted_bypass_axioms ButterflyQueues.SlottedHypercubeBounds.per_node_of_edge_bounds
#check_slotted_bypass_axioms ButterflyQueues.SlottedHypercubeBounds.real_per_node_of_edge_bounds
#check_slotted_bypass_axioms ButterflyQueues.SlottedHypercubeBounds.real_per_edge_of_bound
