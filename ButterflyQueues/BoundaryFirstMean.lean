module
public import ButterflyQueues.BoundaryPoissonInput
public import ButterflyQueues.BoundaryBoundedExpectations
public import ButterflyQueues.PSPoissonFifoPopulationComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BoundaryFirstMean
open Butterfly TailCoupling BilateralButterflyConstruction ClippedPopulation

def count {d : ℕ} (active : Bool) (v : Address d) (cfg : StationaryFirstMerge.Configuration d) : ENNReal :=
  FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg v active) 0)

theorem measurable_count {d : ℕ} (active : Bool) (v : Address d) : Measurable (count active v) :=
  FifoPopulationAccounting.measurable_countOfWork.comp ((MarkedWorkload.measurable_workload 0).comp
    ((measurable_pi_apply active).comp (measurable_pi_apply v)))

theorem input_integral (k : ℕ) {rate : NNReal} (hr : 0 < rate) (active : Bool) (v : Address (k + 1))
    (cap : NNReal) (t : ℝ) :
    (∫ sources, clip cap (FifoPopulationAccounting.population (BoundarySource.external (sources v)) t)
      ∂sourceLaw (k + 1) rate (BoundaryInputs.routingParameter active)) =
    ∫ μ, clip cap (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) t)
      ∂EquilibriumExponential.sourceLaw rate := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr (BoundaryInputs.routingParameter active)
  have hExt := (BoundaryPoissonInput.external_preserving hr (BoundaryInputs.routingParameter active)).comp
    (measurePreserving_eval_infinitePi
      (fun _ : Address (k + 1) => FirstLevelDepartureStreams.samplingLaw rate (BoundaryInputs.routingParameter active)) v)
  have hM : Measurable (fun arrival : ℕ → ℝ => clip cap (FifoPopulationAccounting.population arrival t)) :=
    (measurable_clip cap).comp (FifoPopulationMeasurability.queue id (fun n => measurable_pi_apply n) t)
  have hLeft := hExt.hasLaw.integral_comp hM.aestronglyMeasurable
  have hRight := (BoundaryPoissonInput.canonical_preserving rate).hasLaw.integral_comp hM.aestronglyMeasurable
  exact hLeft.trans hRight.symm

theorem clipped_limit (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (v : Address (k + 1)) (cap : NNReal) :
    Tendsto (fun n : ℕ => ∫ μ, clip cap (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) (n : ℝ))
      ∂EquilibriumExponential.sourceLaw rate) atTop
      (𝓝 (∫ cfg, clip cap (count active v cfg)
        ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active))) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr (BoundaryInputs.routingParameter active)
  let φ : (Arc (k + 1) → ℝ) → ℝ :=
    fun state => clip cap (⌈state (0, (v, active))⌉₊ : ENNReal)
  have hφ : Measurable φ := (measurable_clip cap).comp
    ((measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      (Nat.measurable_ceil.comp (measurable_pi_apply (0, (v, active)))))
  have hLimit := BoundaryBoundedExpectations.observation_limit (k + 1) hr hRate active φ hφ cap
    (fun _ => clip_bound cap _)
  have hRegular := (measurePreserving_eval_infinitePi
    (fun _ : Address (k + 1) => FirstLevelDepartureStreams.samplingLaw rate (BoundaryInputs.routingParameter active)) v).quasiMeasurePreserving.ae (BoundaryPoissonInput.ae_external_regular hr (BoundaryInputs.routingParameter active))
  have hInt (n : ℕ) :
      (∫ sources, φ (BoundaryProtocol.snapshot active (n : ℝ) (BoundaryBoundedExpectations.embed (k + 1) sources))
        ∂sourceLaw (k + 1) rate (BoundaryInputs.routingParameter active)) =
      ∫ μ, clip cap (FifoPopulationAccounting.population (LCFSFinitePopulation.arrival μ 1) (n : ℝ))
        ∂EquilibriumExponential.sourceLaw rate := by
    calc
      _ = ∫ sources, clip cap (FifoPopulationAccounting.population (BoundarySource.external (sources v)) (n : ℝ))
          ∂sourceLaw (k + 1) rate (BoundaryInputs.routingParameter active) := by
        apply integral_congr_ae
        filter_upwards [hRegular] with sources hs
        have hSnap : BoundaryProtocol.snapshot active (n : ℝ) (BoundaryBoundedExpectations.embed (k + 1) sources)
            (0, (v, active)) = (queueWorkload (BoundarySource.external (sources v)) 0 (n : ℝ)).toReal := by
          simp [BoundaryProtocol.snapshot, BoundaryProtocol.inputs, BoundaryBoundedExpectations.embed,
            BoundaryBoundedExpectations.emptyInitial, InitialQueue.empty]
        change clip cap (⌈BoundaryProtocol.snapshot active (n : ℝ)
          (BoundaryBoundedExpectations.embed (k + 1) sources) (0, (v, active))⌉₊ : ENNReal) = _
        rw [hSnap]
        rw [← FifoPopulationAccounting.population_eq_ceil hs.1 hs.2 (n : ℝ) (Nat.cast_nonneg n)]
      _ = _ := input_integral k hr active v cap (n : ℝ)
  have hTarget : (∫ cfg, φ (BoundarySnapshot.snapshot active 0 cfg)
      ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active)) =
      ∫ cfg, clip cap (count active v cfg)
        ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro cfg
    simp [φ, BoundarySnapshot.snapshot, BoundarySnapshot.events, count, FifoPopulationAccounting.countOfWork]
  rw [hTarget] at hLimit
  convert hLimit using 1
  funext n
  exact (hInt n).symm

/-- The active first FIFO queue at either deterministic-routing
endpoint satisfies the same scalar auxiliary population bound. -/
theorem mean_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (v : Address (k + 1)) :
    (∫⁻ cfg, count active v cfg ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active)) ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have := StationaryFirstMerge.law_probability (k + 1) hr (BoundaryInputs.routingParameter active)
  apply mean_le_of_clips _ (measurable_count active v)
  intro cap
  have h := le_of_tendsto_of_tendsto' (clipped_limit k hr hRate active v cap)
    (tendsto_const_nhds : Tendsto (fun _n : ℕ =>
      ∫ path, clip cap (PSFirstExpectation.count 0 path) ∂PSCycles.pathLaw rate) atTop
      (𝓝 (∫ path, clip cap (PSFirstExpectation.count 0 path) ∂PSCycles.pathLaw rate)))
    (fun n => PSPoissonFifoPopulationComparison.clipped_integral_le hr hRate cap (n : ℝ))
  exact (ENNReal.ofReal_le_ofReal h).trans (PSFirstExpectation.port_mean_bound hr hRate cap)
end ButterflyQueues.BoundaryFirstMean
