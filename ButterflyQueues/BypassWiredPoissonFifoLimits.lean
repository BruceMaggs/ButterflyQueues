module
public import ButterflyQueues.BypassWiredNativeFifoHistory
public import ButterflyQueues.BoundedCouplingExpectations
public import ButterflyQueues.FifoPopulationPath
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassWiredPoissonFifoLimits
open Butterfly TailCoupling BypassFiniteStationaryCoupling BypassWiredNativeFifoHistory
abbrev Cube (d : ℕ) := Fin d → Address d → Bool → ENNReal

def view {d : ℕ} (history : JointStationaryNetwork.History d) : Cube d :=
  fun s v port => history s.val (v, port)

theorem measurable_view {d : ℕ} : Measurable (@view d) :=
  measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr
    (fun port => (measurable_pi_apply (v, port)).comp (measurable_pi_apply s.val))))

theorem reference_identDistrib {d : ℕ} {rate : NNReal} {p : unitInterval}
    (M : Construction d rate p) (t : ℝ) :
    IdentDistrib (fun sample => view (M.reference.state t (M.projection sample)))
      (fun sample => view (M.reference.state 0 sample)) M.measure M.reference.base.measure := by
  have hState : IdentDistrib (fun sample => M.reference.state t (M.projection sample))
      (M.reference.state t) M.measure M.reference.base.measure := by
    refine ⟨((JointStationaryNetwork.measurable_state M.reference t).comp
      M.projection_preserving.measurable).aemeasurable,
      (JointStationaryNetwork.measurable_state M.reference t).aemeasurable, ?_⟩
    change M.measure.map (M.reference.state t ∘ M.projection) = _
    rw [← Measure.map_map (JointStationaryNetwork.measurable_state M.reference t)
      M.projection_preserving.measurable, M.projection_preserving.map_eq]
  exact (hState.trans (JointStationaryNetwork.state_identDistrib M.reference t)).comp measurable_view

theorem path_identDistrib (k : ℕ) (wire : Fin (k + 1) → Fin (k + 1)) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) :
    IdentDistrib
      (fun sample => BypassWiredNativeFifoHistory.path (model wire (d := k + 1) hr hp hp' hLoad k (by omega))
        ((model wire hr hp hp' hLoad k (by omega)).noise sample))
      ((BypassWiredOrdinaryHistory.ordinary wire))
      (model wire hr hp hp' hLoad k (by omega)).measure
      ((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) := by
  let M := model wire (d := k + 1) hr hp hp' hLoad k (by omega)
  refine ⟨((BypassWiredNativeFifoHistory.measurable_path M).comp M.noise_preserving.measurable).aemeasurable,
    (BypassWiredOrdinaryHistory.measurable_ordinary wire).aemeasurable, ?_⟩
  change M.measure.map (BypassWiredNativeFifoHistory.path M ∘ M.noise) = _
  rw [← Measure.map_map (BypassWiredNativeFifoHistory.measurable_path M) M.noise_preserving.measurable,
    M.noise_preserving.map_eq, BypassWiredNativeFifoHistory.poisson_path_law]

/-- Concrete bounded-observation limit on the original independent
Poisson future and full iid local-routing law. -/
theorem observation_limit (k : ℕ) (wire : Fin (k + 1) → Fin (k + 1)) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (φ : Cube (k + 1) → ℝ) (hφ : Measurable φ) (K : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n : ℕ => ∫ pair,
        φ ((BypassWiredOrdinaryHistory.ordinary wire) pair (n : ℝ))
          ∂((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
            (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 (∫ sample, φ (view ((model wire (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
        ∂(model wire hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  let M := model wire (d := k + 1) hr hp hp' hLoad k (by omega)
  have hX (n : ℕ) : Measurable (fun sample => BypassWiredNativeFifoHistory.path M (M.noise sample) (n : ℝ)) :=
    (measurable_pi_apply (n : ℝ)).comp ((measurable_path M).comp M.noise_preserving.measurable)
  have hEq : ∀ᵐ sample ∂M.measure, ∀ᶠ n : ℕ in atTop,
      BypassWiredNativeFifoHistory.path M (M.noise sample) (n : ℝ) =
        view (M.reference.state (n : ℝ) (M.projection sample)) := by
    filter_upwards [model_matches wire hr hp hp' hLoad k (by omega)] with sample hSample
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      hSample.2.2] with n hn
    exact congrArg view hn
  have h := BoundedCouplingExpectations.observation_tendsto M.measure M.reference.base.measure
    (fun n sample => BypassWiredNativeFifoHistory.path M (M.noise sample) (n : ℝ))
    (fun n sample => view (M.reference.state (n : ℝ) (M.projection sample)))
    (fun sample => view (M.reference.state 0 sample)) hX
    (fun n => reference_identDistrib M (n : ℝ)) hEq φ hφ K hBound
  have hInt (n : ℕ) := ((path_identDistrib k wire hr hp hp' hLoad).comp
    (hφ.comp (measurable_pi_apply (n : ℝ)))).integral_eq
  convert h using 1
  funext n
  exact hInt n |>.symm
end ButterflyQueues.BypassWiredPoissonFifoLimits
