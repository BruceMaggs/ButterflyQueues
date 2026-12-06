module
public import ButterflyQueues.PSOriginalFifoDecomposition
public import ButterflyQueues.PSConvertedPopulationObservations
public import ButterflyQueues.GlobalPopulationObservations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PSGlobalPopulationObservations
open Butterfly ButterflyDecomposition TailCoupling ClippedPopulation PoissonFifoLimits

theorem component_clip_comparison {d : ℕ} (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (time : ℝ) (n : ℕ) (hn : n ≤ d - 1) :
    ∀ᵐ pair ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      clip cap (PSFifoObservationTransport.psObservation stage fixed rate p time n hn pair) ≤
        PSConvertedPopulationObservations.observation stage fixed rate p cap time n hn pair := by
  filter_upwards [PSFirstPrefixConversion.ae_butterfly_conversion stage fixed hr p hp hp' hLoad time]
    with pair hc
  change clip cap (PSFirstPrefixConversion.firstFifo (PSFirstPrefixConversion.componentLeft fixed pair.1)
    (PSFirstPrefixConversion.componentRight stage fixed pair.1) time +
      FifoPrefixAccounting.prefixPopulation (PSFirstPrefixConversion.early
        (PSFirstPrefixConversion.componentLeft fixed pair.1)
        (PSFirstPrefixConversion.componentRight stage fixed pair.1)) pair.2 time n hn) ≤ _
  apply (clip_mono cap (hc n hn)).trans
  apply (clip_add cap _ _).trans
  exact add_le_add (PSConvertedPopulationObservations.first_clip_le stage fixed cap time pair) le_rfl

theorem component_integral_comparison {d : ℕ} (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (time : ℝ) (n : ℕ) (hn : n ≤ d - 1) :
    (∫ pair, clip cap (PSFifoObservationTransport.originalObservation stage fixed rate p time n hn pair)
      ∂(RoutedPoissonLayerLaw.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) ≤
    ∫ pair, PSConvertedPopulationObservations.observation stage fixed rate p cap time n hn pair
      ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  rw [PSFifoObservationTransport.integral_clips_eq stage fixed hr p hLoad cap time n hn]
  exact integral_mono_ae
    (clip_integrable _ cap (PSFifoObservationTransport.measurable_psObservation stage fixed rate p time n hn))
    (PSConvertedPopulationObservations.observation_integrable stage fixed hr p hLoad cap time n hn)
    (component_clip_comparison stage fixed hr p hp hp' hLoad cap time n hn)

/-- The finite original FIFO system is compared with actual PS first
queues and FIFO tails. Equality of routed-input laws supplies the common
input coupling; no LCFS conversion inequality is used. -/
theorem integral_comparison (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (time : ℝ) (n : ℕ) (hn : n ≤ k + 1) :
    (∫ pair, clip cap (GlobalPopulationObservations.x k time n hn pair)
      ∂GlobalPopulationObservations.law k rate p) ≤
      ∑ fixed : Component (k + 2) 1 (k + 1),
        ∫ pair, PSConvertedPopulationObservations.observation 0 fixed rate p cap time n hn pair
          ∂(PSAuxiliaryLayer.law (Address (k + 2)) rate p).prod (RatedButterfly.routingLaw (k + 1) p) := by
  have := GlobalPopulationObservations.law_probability k hr p
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (RoutedPoissonLayerLaw.law (Address (k + 2)) rate p) := by
    unfold RoutedPoissonLayerLaw.law
    infer_instance
  let f (fixed : Component (k + 2) 1 (k + 1)) :=
    PSFifoObservationTransport.originalObservation 0 fixed rate p time n hn
  let component := PSOriginalFifoDecomposition.component (k + 1)
  have hM (fixed : Component (k + 2) 1 (k + 1)) : Measurable (f fixed) :=
    PSFifoObservationTransport.measurable_originalObservation 0 fixed rate p time n hn
  have hComp (fixed : Component (k + 2) 1 (k + 1)) :=
    PSOriginalFifoDecomposition.component_preserving (k + 1) fixed hr p
  have hI (fixed : Component (k + 2) 1 (k + 1)) : Integrable
      (fun pair => clip cap (f fixed (component fixed pair))) (GlobalPopulationObservations.law k rate p) :=
    (hComp fixed).hasLaw.integrable_comp (clip_integrable _ cap (hM fixed))
  have hClip : ∀ᵐ pair ∂GlobalPopulationObservations.law k rate p,
      clip cap (GlobalPopulationObservations.x k time n hn pair) ≤
        ∑ fixed : Component (k + 2) 1 (k + 1), clip cap (f fixed (component fixed pair)) := by
    filter_upwards [PSOriginalFifoDecomposition.ae_prefix_decomposition (k + 1) hr p hp hp'] with pair hd
    change clip cap (FifoPrefixAccounting.prefixPopulation (StationaryCouplingBase.external pair.1)
      (FirstLevelSourceLaw.positiveRouting (k + 2) pair.2) time (n + 1) (by omega)) ≤ _
    rw [hd time n hn]
    exact PSConvertedPopulationObservations.clip_sum cap Finset.univ _
  calc
    _ ≤ ∫ pair, ∑ fixed : Component (k + 2) 1 (k + 1), clip cap (f fixed (component fixed pair))
        ∂GlobalPopulationObservations.law k rate p :=
      integral_mono_ae (clip_integrable _ cap (GlobalPopulationObservations.measurable_x k hr p time n hn))
        (integrable_finsetSum _ (fun fixed _ => hI fixed)) hClip
    _ = ∑ fixed : Component (k + 2) 1 (k + 1),
        ∫ pair, clip cap (f fixed (component fixed pair)) ∂GlobalPopulationObservations.law k rate p :=
      integral_finsetSum _ (fun fixed _ => hI fixed)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro fixed hf
      have hEq := (hComp fixed).hasLaw.integral_comp
        (((measurable_clip cap).comp (hM fixed)).aestronglyMeasurable)
      exact hEq.le.trans (component_integral_comparison 0 fixed hr p hp hp' hLoad cap time n hn)

/-- Concrete stationary prefix comparison through the PS auxiliary
network, with all input, routing, comparison and limit laws instantiated. -/
theorem stationary_clipped_le (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (cap : NNReal) (n : ℕ) (hn : n ≤ k + 1) :
    (∫ sample, clip cap (population (n + 1) (show n + 1 ≤ k + 2 by omega)
      (view ((NativeFifoHistory.model (d := k + 2) hr hp hp' hLoad (k + 1) (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad (k + 1) (by omega)).reference.base.measure) ≤
      ∑ _fixed : Component (k + 2) 1 (k + 1),
        ((∑ _v : Address (k + 1),
          (PSFirstExpectation.portMean rate p false cap + PSFirstExpectation.portMean rate p true cap)) +
          ∫ sample, clip cap (population n hn
            (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
            ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure) := by
  have hLimit := tendsto_finsetSum Finset.univ (fun fixed _ =>
    PSConvertedPopulationObservations.observation_limit k 0 fixed hr p hp hp' hLoad cap n hn)
  exact le_of_tendsto_of_tendsto'
    (OriginalFifoPopulationLimits.prefix_limit (k + 1) hr p hp hp' hLoad (n + 1) (by omega) cap)
    hLimit (fun j => integral_comparison k hr p hp hp' hLoad cap (j : ℝ) n hn)
end ButterflyQueues.PSGlobalPopulationObservations
