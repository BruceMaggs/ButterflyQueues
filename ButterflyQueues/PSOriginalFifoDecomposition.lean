module
public import ButterflyQueues.GlobalFirstConversion
public import ButterflyQueues.PSFifoObservationTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PSOriginalFifoDecomposition
open Butterfly ButterflyDecomposition TailCoupling FirstLevelPopulationDecomposition
open FirstLevelSourceLaw LCFSFirstPrefixConversion
abbrev Sample (k : ℕ) := (Address (k + 1) → BilateralRenewal.Gaps × ℝ) × (Fin (k + 1) → Marks (k + 1))
def law (k : ℕ) (rate : NNReal) (p : unitInterval) : Measure (Sample k) :=
  (Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
    (RatedButterfly.routingLaw (k + 1) p)
def component (k : ℕ) (fixed : Component (k + 1) 1 k) (pair : Sample k) :=
  ((sourceTail k pair).1, componentRouting k fixed (sourceTail k pair).2)

theorem component_preserving (k : ℕ) (fixed : Component (k + 1) 1 k)
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (component k fixed) (law k rate p)
      ((RoutedPoissonLayerLaw.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw k p)) :=
  FirstLevelSourceLaw.component_preserving k fixed hr p

/-- Pure FIFO decomposition under the original source/routing law.
No auxiliary service discipline is used in this identity. -/
theorem ae_prefix_decomposition (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᵐ pair ∂law k rate p, ∀ t : ℝ, ∀ n : ℕ, ∀ hn : n ≤ k,
      FifoPrefixAccounting.prefixPopulation (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2) t (n + 1) (by omega) =
      ∑ fixed : Component (k + 1) 1 k,
        PSFifoObservationTransport.originalObservation 0 fixed rate p t n hn (component k fixed pair) := by
  filter_upwards [ae_first_inputs k hr p hp hp'] with pair hInput
  intro t n hn
  rw [prefix_decomposition]
  apply Finset.sum_congr rfl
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
  rw [hRoot, hExternal, GlobalFirstConversion.local_marks_eq]
  rfl
end ButterflyQueues.PSOriginalFifoDecomposition
