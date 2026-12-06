module
public import ButterflyQueues.OrdinaryLeftPath
public import ButterflyQueues.ClippedPopulation
public import ButterflyQueues.PSTailExpectationLimits
public import ButterflyQueues.FifoPrefixAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PSPhysicalTailLimits
open Butterfly ButterflyDecomposition TailCoupling ClippedPopulation PoissonFifoLimits
variable {d : ℕ}

theorem ae_inputs_regular (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂PSAuxiliaryLayer.law (Address d) rate p, ∀ v : Address (d - 1),
      Monotone ((PSBoundaryCoupling.componentInputs stage fixed rate p sources).1 v) ∧
        Tendsto ((PSBoundaryCoupling.componentInputs stage fixed rate p sources).1 v) atTop atTop := by
  filter_upwards [PSBoundaryCoupling.ae_good_components stage hr p hp hp' hLoad] with sample hg
  intro v
  have hm : Monotone ((PSBoundaryCoupling.componentInputs stage fixed rate p sample).1 v) :=
    mergeArrivals_monotone _ _ (PSStationaryTails.monotone_replay _) (PSStationaryTails.monotone_replay _)
  have hu := unbounded_of_average _ (rate : ℝ)⁻¹ (inv_pos.mpr (show (0 : ℝ) < rate from hr)) ((hg fixed v).2)
  refine ⟨hm, tendsto_atTop.mpr ?_⟩
  intro b
  obtain ⟨n, hn⟩ := hu b
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact hn.trans (hm hnm)

/-- Bounded stationary limits for actual packet populations in the
converted FIFO tail, rather than a workload-only observation. -/
theorem prefix_limit (k : ℕ) (stage : Fin (k + 2)) (fixed : Component (k + 2) 1 (k + 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (n : ℕ) (hn : n ≤ k + 1) (cap : NNReal) :
    Tendsto (fun j : ℕ => ∫ pair,
      clip cap (FifoPrefixAccounting.prefixPopulation
        ((PSBoundaryCoupling.componentInputs stage fixed rate p pair.1).1) pair.2 (j : ℝ) n hn)
        ∂((PSAuxiliaryLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p))) atTop
      (𝓝 (∫ sample, clip cap (population n hn
        (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
        ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address (k + 2)) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  have hData := (Measure.quasiMeasurePreserving_fst
    (μ := PSAuxiliaryLayer.law (Address (k + 2)) rate p) (ν := RatedButterfly.routingLaw (k + 1) p)).ae
      (ae_inputs_regular stage fixed hr p hp hp' hLoad)
  have hMarks := (Measure.quasiMeasurePreserving_snd
    (μ := PSAuxiliaryLayer.law (Address (k + 2)) rate p) (ν := RatedButterfly.routingLaw (k + 1) p)).ae
      (RatedButterfly.ae_all_stages_good (k + 1) p)
  have hLimit := PSTailExpectationLimits.observation_limit k stage fixed hr p hp hp' hLoad
    (clip cap ∘ population n hn) ((measurable_clip cap).comp (measurable_population n hn)) cap
      (fun _ => clip_bound cap _)
  simp only [Function.comp_def] at hLimit
  change Tendsto (fun j : ℕ => ∫ pair,
      clip cap (population n hn (AdaptiveQueueStateLaw.trajectory (fun _ => FifoLayerAccounting.empty)
        (fun _ => FifoLayerAccounting.empty) (PSBoundaryCoupling.componentInputs stage fixed rate p)
        false pair (j : ℝ))) ∂((PSAuxiliaryLayer.law (Address (k + 2)) rate p).prod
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
end ButterflyQueues.PSPhysicalTailLimits
