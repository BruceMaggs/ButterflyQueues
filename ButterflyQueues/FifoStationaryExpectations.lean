module
public import ButterflyQueues.ButterflyStability
public import ButterflyQueues.BoundedCouplingExpectations
public import ButterflyQueues.FifoPopulationAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.FifoStationaryExpectations
open Butterfly TailCoupling FiniteStationaryCoupling JointStationaryNetwork
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem of_matches (model : Construction d rate p) (hMatches : Matches model)
    (time : ℕ → ℝ) (hTime : Tendsto time atTop atTop)
    (φ : (Arc d → ℝ) → ℝ) (hφ : Measurable φ)
    (K : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n => ∫ sample, φ (finiteSnapshot model (time n) sample) ∂model.measure)
      atTop (𝓝 (∫ sample, φ (snapshot model.reference 0 sample) ∂model.reference.base.measure)) := by
  apply BoundedCouplingExpectations.observation_tendsto model.measure model.reference.base.measure
    (fun n => finiteSnapshot model (time n))
    (fun n sample => snapshot model.reference (time n) (model.projection sample))
    (snapshot model.reference 0) (fun n => measurable_finiteSnapshot model (time n))
    (fun n => reference_identDistrib model (time n)) ?_ φ hφ K hBound
  filter_upwards [hMatches] with sample hSample
  filter_upwards [hTime.eventually hSample.2.2] with n hn
  exact congrArg observe hn

/-- Bounded measurable observations of the actual finite-start network
converge in mean to its constructed stationary law. Stationarity and
coupling are supplied by the concrete queue construction. -/
theorem network_observation (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → InitialLayer d)
    (time : ℕ → ℝ) (hTime : Tendsto time atTop atTop)
    (φ : (Arc d → ℝ) → ℝ) (hφ : Measurable φ)
    (K : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n => ∫ sample,
        φ (finiteSnapshot (network d hd hr hp hp' hLoad initial) (time n) sample)
          ∂(network d hd hr hp hp' hLoad initial).measure)
      atTop (𝓝 (∫ sample,
        φ (snapshot (network d hd hr hp hp' hLoad initial).reference 0 sample)
          ∂(network d hd hr hp hp' hLoad initial).reference.base.measure)) :=
  of_matches _ (network_matches d hd hr hp hp' hLoad initial) time hTime φ hφ K hBound
end ButterflyQueues.FifoStationaryExpectations
