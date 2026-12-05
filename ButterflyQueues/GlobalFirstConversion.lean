module
public import ButterflyQueues.FirstLevelPopulationDecomposition
public import ButterflyQueues.FirstLevelSourceLaw
public import ButterflyQueues.LCFSFirstPrefixConversion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.GlobalFirstConversion
open Butterfly ButterflyDecomposition TailCoupling FirstLevelPopulationDecomposition
open FirstLevelSourceLaw LCFSFirstPrefixConversion

theorem local_marks_eq (k : ℕ) (fixed : Component (k + 1) 1 k)
    (pair : (Address (k + 1) → BilateralRenewal.Gaps × ℝ) × (Fin (k + 1) → Marks (k + 1))) :
    localMarks fixed (positiveRouting (k + 1) pair.2) =
      componentRouting k fixed (sourceTail k pair).2 := by
  funext j v i
  have hStage : stage (show 1 + k ≤ k + 1 by omega) j = j.succ := by
    apply Fin.ext
    simp only [stage, Fin.val_succ]
    omega
  change positiveRouting (k + 1) pair.2 (stage (show 1 + k ≤ k + 1 by omega) j) (assemble fixed v) i = _
  rw [hStage]
  unfold positiveRouting StationaryRouting.shiftFamily StationaryRouting.shift
  rw [ite_eq_right (show j.succ.val ≠ 0 by simp), add_zero]
  rfl

/-- Converting every first-level queue to LCFS can only increase the
physical total population of every finite butterfly prefix. This is on
the original source/full-routing law, with all component inputs identified. -/
theorem ae_prefix_comparison (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
      (RatedButterfly.routingLaw (k + 1) p)), ∀ t : ℝ, ∀ n : ℕ, ∀ hn : n ≤ k,
      FifoPrefixAccounting.prefixPopulation (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2) t (n + 1) (by omega) ≤
      ∑ fixed : Component (k + 1) 1 k,
        (firstLCFS (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1) t +
          FifoPrefixAccounting.prefixPopulation
            (late (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1))
            (componentRouting k fixed (sourceTail k pair).2) t n hn) := by
  have hOrder : ∀ᵐ pair ∂((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
      (RatedButterfly.routingLaw (k + 1) p)), ∀ fixed : Component (k + 1) 1 k, ∀ t : ℝ, ∀ n : ℕ, ∀ hn : n ≤ k,
      firstFifo (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1) t +
        FifoPrefixAccounting.prefixPopulation
          (early (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1))
          (componentRouting k fixed (sourceTail k pair).2) t n hn ≤
      firstLCFS (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1) t +
        FifoPrefixAccounting.prefixPopulation
          (late (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1))
          (componentRouting k fixed (sourceTail k pair).2) t n hn := by
    apply ae_all_iff.mpr
    intro fixed
    exact (component_preserving k fixed hr p).quasiMeasurePreserving.ae
      (ae_butterfly_conversion 0 fixed hr p hp hp' hLoad)
  filter_upwards [ae_first_inputs k hr p hp hp', hOrder] with pair hInput hOrder
  intro t n hn
  rw [prefix_decomposition]
  apply Finset.sum_le_sum
  intro fixed hf
  have hRoot : root fixed (StationaryCouplingBase.external pair.1) (positiveRouting (k + 1) pair.2) t =
      firstFifo (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1) t := by
    unfold root firstFifo
    apply Finset.sum_congr rfl
    intro v hv
    rw [hInput (assemble fixed v) false, hInput (flipBit 0 (assemble fixed v)) true]
    rfl
  have hExternal : localExternal fixed (StationaryCouplingBase.external pair.1) (positiveRouting (k + 1) pair.2) =
      early (componentLeft 0 fixed (sourceTail k pair).1) (componentRight 0 fixed (sourceTail k pair).1) := by
    funext v
    change FifoPrefixAccounting.arrivals (StationaryCouplingBase.external pair.1)
      (positiveRouting (k + 1) pair.2) 1 (by omega) (assemble fixed v) = _
    rw [FifoPrefixAccounting.arrivals_succ]
    change mergeArrivals
      (FifoInitialState.departure (FifoLayerAccounting.routed (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2 0) (assemble fixed v) false) 0)
      (FifoInitialState.departure (FifoLayerAccounting.routed (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2 0) (flipBit 0 (assemble fixed v)) true) 0) = _
    rw [hInput (assemble fixed v) false, hInput (flipBit 0 (assemble fixed v)) true]
    rfl
  rw [hRoot, hExternal, local_marks_eq]
  exact hOrder fixed t n hn
end ButterflyQueues.GlobalFirstConversion
