import ButterflyQueues.Applications.SlottedHypercube
import Lean
open Lean Elab Command

partial def slottedHypercubeClosure (env : Environment) (todo : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name :=
  match todo with
  | [] => seen
  | name :: rest =>
    if seen.contains name || !(name.toString.startsWith "ButterflyQueues." ||
        name.toString.startsWith "_private.ButterflyQueues.") then
      slottedHypercubeClosure env rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | none => slottedHypercubeClosure env rest seen
      | some info =>
        let dependencies := info.type.getUsedConstants.toList ++
          ((info.value? true).map (fun value => value.getUsedConstants.toList)).getD []
        slottedHypercubeClosure env (dependencies ++ rest) seen

run_elab do
  let closure := slottedHypercubeClosure (← getEnv)
    [`ButterflyQueues.SlottedHypercubeFifo.certified_per_edge_bound,
      `ButterflyQueues.SlottedHypercubeFifo.per_node_bound] {}
  logInfo m!"Project declarations in certified slotted hypercube proof: {closure.size}"
  for name in [
      `ButterflyQueues.BilateralStreamAlignment.time_eq_shift,
      `ButterflyQueues.SlottedBilateralAlignment.align_upper,
      `ButterflyQueues.SlottedBypassLayer.arrivals_points,
      `ButterflyQueues.SlottedBypassLayer.diagonal_recursion,
      `ButterflyQueues.SlottedBypassPacketHistory.selected_lifetimes,
      `ButterflyQueues.SlottedBypassPacketHistory.localRealization,
      `ButterflyQueues.BypassPacketRates.nativeProcess_rate,
      `ButterflyQueues.BypassPacketRates.local_arrival_mean,
      `ButterflyQueues.BypassPacketRates.next_outputMeans,
      `ButterflyQueues.SlottedHypercubeInterior.per_edge_bound,
      `ButterflyQueues.SlottedHypercubeInputLaw.rawHistory_preserving,
      `ButterflyQueues.SlottedHypercubeInputLaw.root_births,
      `ButterflyQueues.SlottedHypercubeInputLaw.input_and_routing_law,
      `ButterflyQueues.BypassStationaryRecurrence.edge_bound_interior,
      `ButterflyQueues.SlottedMarkedPopulation.input_mean,
      `ButterflyQueues.SlottedFifoButterfly.boundary_bound,
      `ButterflyQueues.SlottedHypercubeFifo.instantaneousDriven] do
    unless closure.contains name do
      throwError m!"Missing concrete slotted hypercube dependency: {name}"
    logInfo m!"Verified concrete dependency: {name}"
  for name in [
      `ButterflyQueues.SlottedHypercubeBounds.per_edge_of_stationary_coupling,
      `ButterflyQueues.SlottedHypercubeBounds.per_edge_of_decomposition,
      `ButterflyQueues.SlottedMeanBounds.paper_queue_bound,
      `ButterflyQueues.SlottedFifoButterfly.queue_size_bound] do
    if closure.contains name then
      throwError m!"Unexpected conditional or all-unit network shortcut: {name}"
  logInfo "Verified concrete mixed-service stationary construction and joint source/routing law."
