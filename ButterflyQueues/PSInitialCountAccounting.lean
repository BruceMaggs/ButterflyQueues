module
public import ButterflyQueues.PSStationaryTails
public import ButterflyQueues.FifoPrefixAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSInitialCountAccounting
open FiniteCountingWindows PSStationaryTails

theorem tail_count (stream : ℕ → ℝ) (k : ℕ) (time : ℝ) :
    natMeasure stream (Iic time) ≤ (k : ENNReal) + natMeasure (TailCoupling.drop stream k) (Iic time) := by
  let f : ℕ → ENNReal := fun n => Measure.dirac (stream n) (Iic time)
  have hSplit := Summable.sum_add_tsum_nat_add' (f := f) (k := k) CompleteLattice.summable
  have hPrefix : (∑ n ∈ Finset.range k, f n) ≤ (k : ENNReal) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range k, (1 : ENNReal) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [f, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Pi.one_apply]
        split_ifs <;> simp
      _ = _ := by simp
  simp only [natMeasure, Measure.sum_apply _ measurableSet_Iic, TailCoupling.drop]
  change (∑' n, f n) ≤ (k : ENNReal) + ∑' n, f (n + k)
  rw [← hSplit]
  exact add_le_add hPrefix le_rfl

/-- The stationary PS population and the adjusted output tail together
account for at least all post-zero arrivals. The inequality covers the
initial transient without assuming that the queue started empty. -/
theorem upper_balance {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) :
    ∀ᵐ path ∂PSCycles.pathLaw rate,
      natMeasure (arrival path) (Iic time) ≤
        ((PSJointQueue.pathState time path).length : ENNReal) + natMeasure (replay path) (Iic time) := by
  have hIn := (PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae (PoissonFutureCounts.ae_counts hr)
  by_cases hTime : 0 < time
  · have hOut := (PSReverseInput.departures_law hr hRate).quasiMeasurePreserving.ae
      (PoissonFutureCounts.ae_counts hr)
    filter_upwards [PSCyclePopulationBalance.path_balance hr hRate time hTime, hIn, hOut]
      with path hb hi ho
    have hTail := tail_count (output path) (initial path) time
    have hDrop : TailCoupling.drop (output path) (initial path) = replay path := by
      funext n
      simp only [TailCoupling.drop, replay, Nat.add_comm]
    rw [hDrop] at hTail
    change natMeasure (output path) (Iic time) ≤ _ at hTail
    have hCounts : natMeasure (output path) (Iic time) = LCFSCycles.departureProcess path (Ioc 0 time) := ho time
    rw [hCounts] at hTail
    simp only [arrival]
    rw [hi time]
    apply ENNReal.le_of_add_le_add_left (ENNReal.natCast_ne_top (initial path))
    calc
      (initial path : ENNReal) + LCFSCycles.arrivalProcess path (Ioc 0 time) =
          ((PSJointQueue.pathState time path).length : ENNReal) + LCFSCycles.departureProcess path (Ioc 0 time) := hb
      _ ≤ ((PSJointQueue.pathState time path).length : ENNReal) +
          ((initial path : ENNReal) + natMeasure (replay path) (Iic time)) := add_le_add le_rfl hTail
      _ = _ := by ac_rfl
  · filter_upwards [hIn] with path hi
    simp only [arrival]
    rw [hi time, Ioc_eq_empty hTime, measure_empty]
    exact bot_le

end ButterflyQueues.PSInitialCountAccounting

namespace ButterflyQueues.FifoPrefixAccounting
open TailCoupling FifoLayerAccounting

/-- Initial jobs in a stationary auxiliary queue only require an upper
conservation bound; downstream FIFO monotonicity still compares prefixes. -/
theorem prefix_conversion_upper {d : ℕ} (early late : Inputs d) (marks : Fin d → Marks d)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (hOrder : ∀ v k, early v k ≤ late v k) (time : ℝ) (n : ℕ) (hn : n ≤ d)
    (firstEarly firstLate total : ENNReal)
    (hEarly : firstEarly + inputCount early time = total)
    (hLate : total ≤ firstLate + inputCount late time) (hFinite : total ≠ ⊤) :
    firstEarly + prefixPopulation early marks time n hn ≤
      firstLate + prefixPopulation late marks time n hn := by
  have hBalance : (firstEarly + prefixPopulation early marks time n hn) +
      inputCount (arrivals early marks n hn) time = total := by
    rw [add_assoc, conservation early marks hInfinite time n hn]
    exact hEarly
  have hOut : inputCount (arrivals late marks n hn) time ≤ inputCount (arrivals early marks n hn) time := by
    apply Finset.sum_le_sum
    intro v hv
    exact PacketCountAccounting.counts_antitone (arrivals_mono early late marks hOrder n hn v) time
  have hNotTop : inputCount (arrivals early marks n hn) time ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite (by rw [← hBalance]; exact le_add_of_nonneg_left bot_le)
  apply ENNReal.le_of_add_le_add_right hNotTop
  rw [hBalance]
  calc
    total ≤ firstLate + inputCount late time := hLate
    _ = (firstLate + prefixPopulation late marks time n hn) +
        inputCount (arrivals late marks n hn) time := by rw [add_assoc, conservation late marks hInfinite time n hn]
    _ ≤ _ := add_le_add le_rfl hOut
end ButterflyQueues.FifoPrefixAccounting
