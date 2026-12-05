module
public import ButterflyQueues.BoundaryProtocol
public import ButterflyQueues.FifoPopulationAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BoundaryWorkloadDominance
open Butterfly TailCoupling BoundaryQueueCoupling BoundarySnapshot BilateralButterflyConstruction

/-- A downstream unit-service queue on a deterministic path is bounded
by the first FIFO queue viewed at the corresponding shifted time. -/
theorem queues_le_first {d : ℕ} (active : Bool) (roots : Address d → Queue)
    (level : ℕ) (v : Address d) (t : ℝ) :
    bilateralWorkload (BoundaryProtocol.queues active roots level v).arrival.time
      (BoundaryProtocol.queues active roots level v).departure.time t ≤
    bilateralWorkload (roots (origin active level v)).arrival.time
      (roots (origin active level v)).departure.time (t - (level : ℝ)) := by
  cases level with
  | zero => simp only [BoundaryProtocol.queues, origin, Nat.cast_zero, sub_zero, le_refl]
  | succ level =>
    unfold bilateralWorkload
    apply iSup_le
    intro i
    split_ifs with hi
    · have hArrival : (BoundaryProtocol.queues active roots (level + 1) v).arrival.time i =
          (roots (origin active (level + 1) v)).departure.time i + (level : ℝ) := by
        change (BoundaryProtocol.queues active roots level (upstream active level v)).departure.time i = _
        rw [BoundaryProtocol.departure_time]
        rfl
      rw [hArrival] at hi
      have hRoot : (roots (origin active (level + 1) v)).arrival.time i ≤ t - ((level + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [(roots (origin active (level + 1) v)).release i]
      apply le_iSup_of_le i
      rw [ite_eq_left hRoot]
      apply ENNReal.ofReal_le_ofReal
      rw [BoundaryProtocol.departure_time]
      linarith
    · exact zero_le

theorem count_mono {a b : ENNReal} (hb : b ≠ ⊤) (h : a ≤ b) :
    FifoPopulationAccounting.countOfWork a ≤ FifoPopulationAccounting.countOfWork b := by
  unfold FifoPopulationAccounting.countOfWork
  exact_mod_cast Nat.ceil_mono (ENNReal.toReal_mono hb h)

theorem counts_le_first {d : ℕ} (active : Bool) (roots : Address d → Queue)
    (level : ℕ) (v : Address d) (t : ℝ) :
    FifoPopulationAccounting.countOfWork (bilateralWorkload (BoundaryProtocol.queues active roots level v).arrival.time
      (BoundaryProtocol.queues active roots level v).departure.time t) ≤
    FifoPopulationAccounting.countOfWork (bilateralWorkload (roots (origin active level v)).arrival.time
      (roots (origin active level v)).departure.time (t - (level : ℝ))) :=
  count_mono (bilateralWorkload_ne_top _ _ (roots (origin active level v)).departure.ordered _)
    (queues_le_first active roots level v t)

theorem ae_reference_le_first {d : ℕ} {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (level : ℕ) (v : Address d) (t : ℝ) :
    ∀ᵐ cfg ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active),
      FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (events active cfg level v active) t) ≤
        FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg (origin active level v) active) (t - (level : ℝ))) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr (BoundaryInputs.routingParameter active)
  have hFamily : ∀ᵐ sources ∂sourceLaw d rate (BoundaryInputs.routingParameter active),
      ∀ v, BoundarySource.Good rate active (sources v) := by
    apply ae_all_iff.mpr
    intro v
    exact (measurePreserving_eval_infinitePi _ v).quasiMeasurePreserving.ae (BoundarySource.ae_good hr hRate active)
  have hSet : MeasurableSet {cfg : StationaryFirstMerge.Configuration d |
      FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (events active cfg level v active) t) ≤
        FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg (origin active level v) active) (t - (level : ℝ)))} :=
    measurableSet_le (FifoPopulationAccounting.measurable_countOfWork.comp
      ((MarkedWorkload.measurable_workload t).comp (measurable_events active level v active)))
      (FifoPopulationAccounting.measurable_countOfWork.comp
        ((MarkedWorkload.measurable_workload _).comp
          ((measurable_pi_apply active).comp (measurable_pi_apply (origin active level v)))))
  rw [← sourceLaw_map_configuration d hr (BoundaryInputs.routingParameter active)]
  apply (ae_map_iff (measurable_configuration d).aemeasurable hSet).mpr
  filter_upwards [hFamily] with sources hg
  choose roots hPos hSep hWork hCounts hMean using
    (fun v => BoundarySource.regular_queue hr active (sources v) (hg v))
  have h := counts_le_first active roots level v t
  rw [BoundaryProtocol.reference_workload active roots (configuration sources) hWork hCounts level v t,
    hWork (origin active level v) (t - (level : ℝ))] at h
  exact h
end ButterflyQueues.BoundaryWorkloadDominance
