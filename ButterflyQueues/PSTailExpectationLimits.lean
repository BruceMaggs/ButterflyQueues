module
public import ButterflyQueues.PoissonFifoLimits
public import ButterflyQueues.PSBoundaryStateLaw
public import ButterflyQueues.PopulationPathLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency true
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PSTailExpectationLimits
open Butterfly ButterflyDecomposition TailCoupling PoissonFifoLimits

/-- The converted network's actual FIFO tail has the bounded stationary
expectation limit of the smaller ordinary FIFO butterfly. -/
theorem observation_limit (k : ℕ) (stage : Fin (k + 2))
    (fixed : Component (k + 2) 1 (k + 1)) {rate : NNReal} (hr : 0 < rate)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (φ : Cube (k + 1) → ℝ) (hφ : Measurable φ) (K : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n : ℕ => ∫ pair,
      φ (AdaptiveQueueStateLaw.trajectory (fun _ => FifoLayerAccounting.empty)
        (fun _ => FifoLayerAccounting.empty)
        (PSBoundaryCoupling.componentInputs stage fixed rate p) false pair (n : ℝ))
        ∂((PSAuxiliaryLayer.law (Address (k + 2)) rate p).prod
          (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 (∫ sample, φ (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
        ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address (k + 2)) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  let P := (PSAuxiliaryLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p)
  let left := AdaptiveQueueStateLaw.trajectory (fun _ => FifoLayerAccounting.empty)
    (fun _ => FifoLayerAccounting.empty) (PSBoundaryCoupling.componentInputs stage fixed rate p) false
  let right := AdaptiveQueueStateLaw.trajectory (fun _ => FifoLayerAccounting.empty)
    (fun _ => FifoLayerAccounting.empty) (PSBoundaryCoupling.componentInputs stage fixed rate p) true
  have hLeft : Measurable left := AdaptiveQueueStateLaw.measurable_trajectory_left _ _
    (PSBoundaryRouting.measurable_external stage fixed rate p)
  have hRight : Measurable right := PopulationPathLaw.measurable_right
    (PSAuxiliaryLayer.law (Address (k + 2)) rate p) p _ _ _
      (PSBoundaryRouting.measurable_external stage fixed rate p)
  have hIdent : IdentDistrib right (PSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)) P
      ((Measure.infinitePi (fun _ : Address (k + 1) => PSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) :=
    ⟨hRight.aemeasurable, (PSBoundaryStateLaw.measurable_ordinary _).aemeasurable,
      PSBoundaryStateLaw.poisson_right_path_law stage fixed hr p hLoad _ _⟩
  have hLeftInt (n : ℕ) : Integrable (fun pair => φ (left pair (n : ℝ))) P :=
    (integrable_const K).mono'
      (hφ.comp ((measurable_pi_apply (n : ℝ)).comp hLeft)).aestronglyMeasurable
      (Eventually.of_forall (fun pair => hBound _))
  have hRightInt (n : ℕ) : Integrable (fun pair => φ (right pair (n : ℝ))) P :=
    (integrable_const K).mono'
      (hφ.comp ((measurable_pi_apply (n : ℝ)).comp hRight)).aestronglyMeasurable
      (Eventually.of_forall (fun pair => hBound _))
  have hDiff := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => 2 * K)
    (F := fun (n : ℕ) pair => φ (left pair (n : ℝ)) - φ (right pair (n : ℝ))) (f := fun _ => (0 : ℝ))
    (fun n => ((hφ.comp ((measurable_pi_apply (n : ℝ)).comp hLeft)).sub
      (hφ.comp ((measurable_pi_apply (n : ℝ)).comp hRight))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (fun pair =>
      (norm_sub_le _ _).trans (by linarith [hBound (left pair (n : ℝ)), hBound (right pair (n : ℝ))]))) ?_
  swap
  · filter_upwards [PSBoundaryStateLaw.eventual_path_agreement stage fixed hr p hp hp' hLoad
      (fun _ => FifoLayerAccounting.empty) (fun _ => FifoLayerAccounting.empty)] with pair hPair
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hPair]
      with n hn
    simp only [show left pair (n : ℝ) = right pair (n : ℝ) from hn, sub_self]
  have hIntSub (n : ℕ) : (∫ pair, φ (left pair (n : ℝ)) - φ (right pair (n : ℝ)) ∂P) =
      (∫ pair, φ (left pair (n : ℝ)) ∂P) - ∫ pair, φ (right pair (n : ℝ)) ∂P :=
    integral_sub (hLeftInt n) (hRightInt n)
  change Tendsto (fun n : ℕ => ∫ pair, φ (left pair (n : ℝ)) - φ (right pair (n : ℝ)) ∂P)
    atTop (𝓝 (∫ _pair, (0 : ℝ) ∂P)) at hDiff
  simp only [hIntSub, integral_zero] at hDiff
  have hOrdinary := PoissonFifoLimits.observation_limit k hr hp hp' hLoad φ hφ K hBound
  have hSame (n : ℕ) := (hIdent.comp (hφ.comp (measurable_pi_apply (n : ℝ)))).integral_eq
  simp only [show k + 2 - 1 = k + 1 by omega, Function.comp_def] at hSame
  have hRightLim : Tendsto (fun n : ℕ => ∫ pair, φ (right pair (n : ℝ)) ∂P) atTop
      (𝓝 (∫ sample, φ (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
        ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
    convert hOrdinary using 1
    funext n
    exact hSame n
  have hSum := hDiff.add hRightLim
  dsimp only [left, P] at hSum
  simp only [show k + 2 - 1 = k + 1 by omega, sub_add_cancel, zero_add] at hSum
  exact hSum
end ButterflyQueues.PSTailExpectationLimits
