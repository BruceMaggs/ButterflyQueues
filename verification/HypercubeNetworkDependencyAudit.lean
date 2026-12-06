import ButterflyQueues.Applications.Hypercube
import Lean
open Lean Elab Command

partial def hypercubeProofClosure (env : Environment) (todo : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name :=
  match todo with
  | [] => seen
  | name :: rest =>
    if seen.contains name || !(name.toString.startsWith "ButterflyQueues." ||
        name.toString.startsWith "_private.ButterflyQueues.") then
      hypercubeProofClosure env rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | none => hypercubeProofClosure env rest seen
      | some info =>
        let dependencies := info.type.getUsedConstants.toList ++
          ((info.value? true).map (fun value => value.getUsedConstants.toList)).getD []
        hypercubeProofClosure env (dependencies ++ rest) seen

run_elab do
  let closure := hypercubeProofClosure (← getEnv)
    [`ButterflyQueues.HypercubeStationaryFifo.per_edge_bound,
     `ButterflyQueues.HypercubeStationaryFifo.per_node_bound] {}
  logInfo m!"Project declarations in hypercube-bound dependency closure: {closure.size}"
  for name in [
      `ButterflyQueues.BypassStationaryRecurrence.recurrence,
      `ButterflyQueues.BypassFirstPopulationConversion.prefix_comparison,
      `ButterflyQueues.BypassFirstObservationTransport.integral_left_eq,
      `ButterflyQueues.BypassPSTailLimits.clipped_population_limit,
      `ButterflyQueues.BypassPSBoundaryCoupling.source_matches,
      `ButterflyQueues.BypassWiredSymmetry.rotated_prefix_mean,
      `ButterflyQueues.ClippedComparison.mean_le_uniform_add,
      `ButterflyQueues.PSPopulationMean.population_lintegral,
      `ButterflyQueues.HypercubeMeanReduction.edge_bound_of_prefix_recurrence] do
    unless closure.contains name do
      throwError m!"Expected concrete mixed-network dependency absent: {name}"
    logInfo m!"Verified concrete dependency: {name}"
  for name in [
      `ButterflyQueues.CanonicalFifoButterfly.queue_size_bound,
      `ButterflyQueues.StationaryPrefixRecurrence.recurrence,
      `ButterflyQueues.StationarySwitchMeans.queue_size_bound_interior,
      `ButterflyQueues.PSGlobalPopulationObservations.stationary_clipped_le,
      `ButterflyQueues.LCFSFirstPrefixConversion.ae_butterfly_conversion,
      `ButterflyQueues.GlobalPopulationObservations.stationary_clipped_le] do
    if closure.contains name then
      throwError m!"Old all-unit-service network comparison remains in hypercube proof: {name}"
    logInfo m!"Verified old network comparison absent: {name}"
