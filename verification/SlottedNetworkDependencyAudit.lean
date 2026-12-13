import ButterflyQueues.Applications.SlottedButterfly
import Lean
open Lean Elab Command

partial def slottedProofClosure (env : Environment) (todo : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name :=
  match todo with
  | [] => seen
  | name :: rest =>
    if seen.contains name || !(name.toString.startsWith "ButterflyQueues." ||
        name.toString.startsWith "_private.ButterflyQueues.") then
      slottedProofClosure env rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | none => slottedProofClosure env rest seen
      | some info =>
        let dependencies := info.type.getUsedConstants.toList ++
          ((info.value? true).map (fun value => value.getUsedConstants.toList)).getD []
        slottedProofClosure env (dependencies ++ rest) seen

run_elab do
  let closure := slottedProofClosure (← getEnv)
    [`ButterflyQueues.SlottedFifoButterfly.certified_queue_size_bound] {}
  logInfo m!"Project declarations in certified slotted-bound dependency closure: {closure.size}"
  for name in [
      `ButterflyQueues.SlottedFifoButterfly.canonicalDriven,
      `ButterflyQueues.SlottedSourceProvenance.native_input_and_routing_law,
      `ButterflyQueues.SlottedRoutingLaw.rawHistory_preserving,
      `ButterflyQueues.SlottedBoundaryLaw.input_and_routing_law,
      `ButterflyQueues.SlottedBoundaryLaw.zero_input_and_routing_law,
      `ButterflyQueues.SlottedSourceProvenance.rounded_root_births,
      `ButterflyQueues.SlottedStationaryRecords.expected_eq,
      `ButterflyQueues.SlottedMarkedPopulation.batch_mean,
      `ButterflyQueues.SlottedMarkedPopulation.input_mean,
      `ButterflyQueues.NativeRateCalibration.native_rate,
      `ButterflyQueues.StationarySwitchMeans.queue_size_bound_interior,
      `ButterflyQueues.SlottedBoundaryRecords.first_mean_bound,
      `ButterflyQueues.SlottedBoundaryRecords.cascade_mean] do
    unless closure.contains name do
      throwError m!"Expected concrete slotted-network dependency absent: {name}"
    logInfo m!"Verified concrete dependency: {name}"
  if closure.contains `ButterflyQueues.SlottedMeanBounds.paper_queue_bound then
    throwError "The final bound must not be a mere invocation of the conditional prefix algebra"
  logInfo "Verified: final application constructs its inputs; it does not assume the prefix comparison."
