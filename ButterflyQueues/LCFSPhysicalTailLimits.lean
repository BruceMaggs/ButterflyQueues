module
public import ButterflyQueues.OrdinaryLeftPath
public import ButterflyQueues.ClippedPopulation
public import ButterflyQueues.LCFSTailExpectationLimits
public import ButterflyQueues.LCFSFirstPrefixConversion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.LCFSPhysicalTailLimits
open Butterfly ButterflyDecomposition TailCoupling ClippedPopulation PoissonFifoLimits
variable {d : ℕ}

theorem ae_inputs_regular (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂LCFSRoutedLayer.law (Address d) rate p, ∀ v : Address (d - 1),
      Monotone ((LCFSBoundaryCoupling.componentInputs stage fixed rate p sources).1 v) ∧
        Tendsto ((LCFSBoundaryCoupling.componentInputs stage fixed rate p sources).1 v) atTop atTop := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have hEval (w : Address d) : MeasurePreserving
      (fun sources : LCFSRoutedLayer.Sample (Address d) => sources w)
      (LCFSRoutedLayer.law (Address d) rate p) (FirstLevelDepartureStreams.samplingLaw rate p) :=
    measurePreserving_eval_infinitePi _ w
  apply ae_all_iff.mpr
  intro v
  have hL := ((RoutedPoissonSourceLaw.input_preserving hr p false).comp
    (hEval (assemble fixed v))).quasiMeasurePreserving.ae
      (LCFSFirstPrefixConversion.ae_good (LCFSMergedTails.port_rate_pos hr p hp hp' false)
        (LCFSRoutedSwitch.port_load rate p hLoad false))
  have hR := ((RoutedPoissonSourceLaw.input_preserving hr p true).comp
    (hEval (flipBit stage (assemble fixed v)))).quasiMeasurePreserving.ae
      (LCFSFirstPrefixConversion.ae_good (LCFSMergedTails.port_rate_pos hr p hp hp' true)
        (LCFSRoutedSwitch.port_load rate p hLoad true))
  filter_upwards [hL, hR] with sources hl hr
  have hmL := LCFSStationaryTails.replay_monotone _ hl.1 hl.2.1 1
  have hmR := LCFSStationaryTails.replay_monotone _ hr.1 hr.2.1 1
  exact ⟨mergeArrivals_monotone _ _ hmL hmR,
    NatMergePoints.future hmL hmR (LCFSStationaryTails.replay_future _ hl.1 hl.2.1 1)
      (LCFSStationaryTails.replay_future _ hr.1 hr.2.1 1)⟩

/-- Bounded stationary limits for actual packet populations in the
converted FIFO tail, rather than a workload-only observation. -/
theorem prefix_limit (k : ℕ) (stage : Fin (k + 2)) (fixed : Component (k + 2) 1 (k + 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (n : ℕ) (hn : n ≤ k + 1) (cap : NNReal) :
    Tendsto (fun j : ℕ => ∫ pair,
      clip cap (FifoPrefixAccounting.prefixPopulation
        ((LCFSBoundaryCoupling.componentInputs stage fixed rate p pair.1).1) pair.2 (j : ℝ) n hn)
        ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 (∫ sample, clip cap (population n hn
        (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
        ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address (k + 2)) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  have hData := (Measure.quasiMeasurePreserving_fst
    (μ := LCFSRoutedLayer.law (Address (k + 2)) rate p) (ν := RatedButterfly.routingLaw (k + 1) p)).ae
      (ae_inputs_regular stage fixed hr p hp hp' hLoad)
  have hMarks := (Measure.quasiMeasurePreserving_snd
    (μ := LCFSRoutedLayer.law (Address (k + 2)) rate p) (ν := RatedButterfly.routingLaw (k + 1) p)).ae
      (RatedButterfly.ae_all_stages_good (k + 1) p)
  have hLimit := LCFSTailExpectationLimits.observation_limit k stage fixed hr p hp hp' hLoad
    (clip cap ∘ population n hn) ((measurable_clip cap).comp (measurable_population n hn)) cap
      (fun _ => clip_bound cap _)
  simp only [Function.comp_def] at hLimit
  change Tendsto (fun j : ℕ => ∫ pair,
      clip cap (population n hn (AdaptiveQueueStateLaw.trajectory (fun _ => FifoLayerAccounting.empty)
        (fun _ => FifoLayerAccounting.empty) (LCFSBoundaryCoupling.componentInputs stage fixed rate p)
        false pair (j : ℝ))) ∂((LCFSRoutedLayer.law (Address (k + 2)) rate p).prod
          (RatedButterfly.routingLaw (k + 1) p))) atTop _ at hLimit
  convert hLimit using 1
  funext j
  apply integral_congr_ae
  filter_upwards [hData, hMarks] with pair hRegular hMarks
  rw [OrdinaryLeftPath.trajectory_eq]
  apply congrArg (clip cap)
  apply physical_prefix _ _ hRegular ?_ (j : ℝ) (Nat.cast_nonneg j) n hn
  intro s v port
  exact routing_infinite_of_density _ _ (FirstLevelDepartureStreams.port_positive p hp hp' port)
    ((hMarks s v).2.1 port)
end ButterflyQueues.LCFSPhysicalTailLimits
