import ButterflyQueues
import Lean
open Lean Elab Command

partial def projectProofClosure (env : Environment) (todo : List Name)
    (seen : Std.HashSet Name) : Std.HashSet Name :=
  match todo with
  | [] => seen
  | name :: rest =>
    if seen.contains name || !(name.toString.startsWith "ButterflyQueues." || name.toString.startsWith "_private.ButterflyQueues.") then
      projectProofClosure env rest seen
    else
      let seen := seen.insert name
      match env.find? name with
      | none => projectProofClosure env rest seen
      | some info =>
        let dependencies := info.type.getUsedConstants.toList ++
          ((info.value? true).map (fun value => value.getUsedConstants.toList)).getD []
        projectProofClosure env (dependencies ++ rest) seen

run_elab do
  let closure := projectProofClosure (← getEnv)
    [`ButterflyQueues.CanonicalFifoButterfly.queue_size_bound] {}
  logInfo m!"Project declarations in main-bound dependency closure: {closure.size}"
  for name in [
      `ButterflyQueues.PSPopulationMean.population_mean,
      `ButterflyQueues.PSFirstPrefixConversion.ae_butterfly_conversion,
      `ButterflyQueues.PSGlobalPopulationObservations.stationary_clipped_le,
      `ButterflyQueues.PSPoissonFifoPopulationComparison.clipped_integral_le] do
    unless closure.contains name do
      throwError m!"Expected PS theorem absent from main-bound proof: {name}"
    logInfo m!"Verified PS dependency: {name}"
  for name in [
      `ButterflyQueues.LCFSFirstPrefixConversion.ae_butterfly_conversion,
      `ButterflyQueues.GlobalFirstConversion.ae_prefix_comparison,
      `ButterflyQueues.GlobalPopulationObservations.stationary_clipped_le,
      `ButterflyQueues.LCFSFirstExpectation.first_mean_bound,
      `ButterflyQueues.PoissonFifoPopulationComparison.clipped_integral_le] do
    if closure.contains name then
      throwError m!"Old LCFS network comparison remains in main-bound proof: {name}"
    logInfo m!"Verified old auxiliary comparison absent: {name}"
