module
public import ButterflyQueues.BoundaryFirstMean
public import ButterflyQueues.BoundaryWorkloadDominance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BoundarySwitchMean
open Butterfly TailCoupling BoundarySnapshot

def population {d : ℕ} (active : Bool) (j : Fin d) (v : Address d)
    (cfg : StationaryFirstMerge.Configuration d) : ENNReal :=
  FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (events active cfg j.val v active) 0) +
    FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (events active cfg j.val v (!active)) 0)

theorem population_eq_active {d : ℕ} (active : Bool) (j : Fin d) (v : Address d)
    (cfg : StationaryFirstMerge.Configuration d) :
    population active j v cfg = FifoPopulationAccounting.countOfWork
      (MarkedWorkload.workload (events active cfg j.val v active) 0) := by
  have hEmpty : events active cfg j.val v (!active) = 0 := by simp [events]
  unfold population
  rw [hEmpty]
  simp [MarkedWorkload.workload, FifoPopulationAccounting.countOfWork]

def nodeMean (k : ℕ) (rate : NNReal) (active : Bool) (j : Fin (k + 1)) (v : Address (k + 1)) : ENNReal :=
  ∫⁻ cfg, population active j v cfg ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active)

theorem first_time_integral (k : ℕ) {rate : NNReal} (hr : 0 < rate) (active : Bool)
    (v : Address (k + 1)) (t : ℝ) :
    (∫⁻ cfg, FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg v active) t)
      ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active)) =
    ∫⁻ cfg, BoundaryFirstMean.count active v cfg
      ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active) := by
  have hM : Measurable (fun state : Arc (k + 1) → ℝ => (⌈state (0, (v, active))⌉₊ : ENNReal)) :=
    (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      (Nat.measurable_ceil.comp (measurable_pi_apply (0, (v, active))))
  have h := ((BoundarySnapshot.snapshot_identDistrib hr active t).comp hM).lintegral_eq
  simpa [Function.comp_def, BoundarySnapshot.snapshot, events,
    BoundaryFirstMean.count, FifoPopulationAccounting.countOfWork] using h

/-- Every switch at a deterministic-routing endpoint is bounded by
the scalar auxiliary queue, with the inactive queue genuinely empty. -/
theorem mean_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (j : Fin (k + 1)) (v : Address (k + 1)) :
    nodeMean k rate active j v ≤ ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  unfold nodeMean
  calc
    _ = ∫⁻ cfg, FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (events active cfg j.val v active) 0)
        ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active) :=
      lintegral_congr (fun cfg => population_eq_active active j v cfg)
    _ ≤ ∫⁻ cfg, FifoPopulationAccounting.countOfWork
        (MarkedWorkload.workload (cfg (origin active j.val v) active) (0 - (j.val : ℝ)))
        ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active) :=
      lintegral_mono_ae (BoundaryWorkloadDominance.ae_reference_le_first hr hRate active j.val v 0)
    _ = _ := first_time_integral k hr active (origin active j.val v) _
    _ ≤ _ := BoundaryFirstMean.mean_bound k hr hRate active _

theorem queue_size_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (active : Bool)
    (hLoad : (rate : ℝ) * max (BoundaryInputs.routingParameter active : ℝ)
      (1 - (BoundaryInputs.routingParameter active : ℝ)) < 1)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    nodeMean k rate active j v ≤ ENNReal.ofReal
      (((rate : ℝ) * (BoundaryInputs.routingParameter active : ℝ)) /
        (1 - (rate : ℝ) * (BoundaryInputs.routingParameter active : ℝ)) +
        ((rate : ℝ) * (1 - (BoundaryInputs.routingParameter active : ℝ))) /
          (1 - (rate : ℝ) * (1 - (BoundaryInputs.routingParameter active : ℝ)))) := by
  have hRate := (BoundaryInputs.load_iff rate active).mp hLoad
  have h := mean_bound k hr hRate active j v
  cases active <;> simpa [BoundaryInputs.routingParameter] using h
end ButterflyQueues.BoundarySwitchMean
