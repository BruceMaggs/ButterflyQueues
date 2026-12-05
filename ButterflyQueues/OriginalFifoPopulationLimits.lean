module
public import ButterflyQueues.FirstLevelSourceLaw
public import ButterflyQueues.ClippedPopulation
public import ButterflyQueues.FifoPopulationMeasurability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.OriginalFifoPopulationLimits
open Butterfly TailCoupling FirstLevelSourceLaw ClippedPopulation PoissonFifoLimits

theorem ae_external_regular (d : ℕ) {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ data ∂Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate),
      ∀ v, Monotone (StationaryCouplingBase.external data v) ∧
        Tendsto (StationaryCouplingBase.external data v) atTop atTop := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hState : MeasurePreserving BilateralRenewal.state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨BilateralRenewal.measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  have hFuture : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      Tendsto (NativePoissonFuture.future pair) atTop atTop := by
    filter_upwards [NativePoissonFuture.ae_future_eq hr,
      hState.quasiMeasurePreserving.ae (PoissonFutureStream.ae_future hr)] with pair he hf
    rw [he]
    exact hf
  apply ae_all_iff.mpr
  intro v
  filter_upwards [(measurePreserving_eval_infinitePi
    (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate) v).quasiMeasurePreserving.ae hFuture]
    with data hf
  refine ⟨?_, hf⟩
  intro i j hij
  exact sub_le_sub_right (BilateralRenewal.anchor_monotone _ (by omega)) _

/-- The actual finite FIFO packet population, on the same original
space used for first-level conversion, has its constructed stationary
bounded-expectation limit. -/
theorem prefix_limit (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (n : ℕ) (hn : n ≤ k + 1) (cap : NNReal) :
    Tendsto (fun j : ℕ => ∫ pair,
      clip cap (FifoPrefixAccounting.prefixPopulation (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2) (j : ℝ) n hn)
        ∂((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
          (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 (∫ sample, clip cap (population n hn
        (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
        ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hData := (Measure.quasiMeasurePreserving_fst
    (μ := Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate))
    (ν := RatedButterfly.routingLaw (k + 1) p)).ae (ae_external_regular (k + 1) hr)
  have hMarks := (Measure.quasiMeasurePreserving_snd
    (μ := Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate))
    (ν := RatedButterfly.routingLaw (k + 1) p)).ae
      ((positiveRouting_preserving (k + 1) p).quasiMeasurePreserving.ae
        (RatedButterfly.ae_all_stages_good (k + 1) p))
  have hLimit := ClippedPopulation.ordinary_limit k hr hp hp' hLoad n hn cap
  have hInt (j : ℕ) :
      (∫ pair, clip cap (FifoPrefixAccounting.prefixPopulation (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2) (j : ℝ) n hn)
        ∂((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
          (RatedButterfly.routingLaw (k + 1) p))) =
      ∫ pair, clip cap (population n hn (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) pair (j : ℝ)))
        ∂((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
          (RatedButterfly.routingLaw (k + 1) p)) := by
    have hObs : Measurable (fun pair => clip cap (population n hn
        (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) pair (j : ℝ)))) :=
      (measurable_clip cap).comp ((measurable_population n hn).comp
        ((measurable_pi_apply (j : ℝ)).comp (LCFSBoundaryStateLaw.measurable_ordinary _)))
    have hLaw := (ordinary_preserving (k + 1) hr p).hasLaw.integral_comp hObs.aestronglyMeasurable
    calc
      _ = ∫ pair, clip cap (population n hn (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)
          (StationaryCouplingBase.external pair.1, positiveRouting (k + 1) pair.2) (j : ℝ)))
          ∂((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
            (RatedButterfly.routingLaw (k + 1) p)) := by
        apply integral_congr_ae
        filter_upwards [hData, hMarks] with pair hRegular hGood
        apply congrArg (clip cap)
        apply physical_prefix _ _ hRegular ?_ (j : ℝ) (Nat.cast_nonneg j) n hn
        intro s v port
        exact routing_infinite_of_density _ _ (FirstLevelDepartureStreams.port_positive p hp hp' port)
          ((hGood s v).2.1 port)
      _ = _ := by simpa only [Function.comp_def, Prod.map_apply, Prod.map] using hLaw
  convert hLimit using 1
  funext j
  exact hInt j
end ButterflyQueues.OriginalFifoPopulationLimits
