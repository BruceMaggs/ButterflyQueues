module
public import ButterflyQueues.BypassFirstObservationTransport
public import ButterflyQueues.BypassPSTailLimits
public import ButterflyQueues.BypassStationaryExpectation
public import ButterflyQueues.BypassWiredSymmetry
public import ButterflyQueues.HypercubeMeanReduction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassStationaryRecurrence
open Butterfly JointStationaryNetwork BypassStationaryRelabel
variable {rate : NNReal} {p : unitInterval}

def ordinaryModel (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : StatefulLayer (k + 1) rate p :=
  (BypassNativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference

def rotatedModel (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : StatefulLayer (k + 1) rate p :=
  (BypassWiredNativeFifoHistory.model BypassPoissonBoundary.incomingStage hr hp hp' hLoad k (by omega)).reference

def prefixMean {d : ℕ} (M : StatefulLayer d rate p) (n : ℕ) : ENNReal :=
  ∫⁻ sample, prefixPopulation n (M.state 0 sample) ∂M.base.measure

def levelBound (d : ℕ) (rate : NNReal) (p : unitInterval) : ℝ :=
  Fintype.card (Address d) * Hypercube.edgeBound rate p

theorem levelBound_nonneg (d : ℕ) (hLoad : (rate : ℝ) * p < 1) : 0 ≤ levelBound d rate p :=
  mul_nonneg (Nat.cast_nonneg _) (Hypercube.edgeBound_nonneg rate p hLoad)

theorem ofReal_levelBound (d : ℕ) : ENNReal.ofReal (levelBound d rate p) =
    ∑ _v : Address d, ENNReal.ofReal (Hypercube.edgeBound rate p) := by
  simp only [levelBound, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rotated_mean_eq (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) :
    prefixMean (rotatedModel k hr hp hp' hLoad) n = prefixMean (ordinaryModel k hr hp hp' hLoad) n := by
  have hh := BypassWiredSymmetry.rotated_prefix_mean (d := k + 1) hr hp hp' hLoad k (by omega) n 0
  rw [BypassWiredSymmetry.id_reference] at hh
  exact hh

theorem uniform_root_bound {d : ℕ} (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (cap : NNReal) (t : ℝ) :
    (∫ pair : BypassPSLayer.Sample (Address d) × (Fin d → TailCoupling.Marks d),
      ClippedPopulation.clip cap (BypassFirstPopulationConversion.firstPS pair.1 t)
      ∂(BypassPSLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw d p)) ≤ levelBound d rate p := by
  have := BypassPSLayer.law_probability (Address d) rate p hLoad
  have hm : Measurable (fun sample : BypassPSLayer.Sample (Address d) =>
      ClippedPopulation.clip cap (BypassFirstPopulationConversion.firstPS sample t)) :=
    (ClippedPopulation.measurable_clip cap).comp (BypassFirstPopulationConversion.measurable_firstPS t)
  have hi := (measurePreserving_fst (μ := BypassPSLayer.law (Address d) rate p)
    (ν := RatedButterfly.routingLaw d p)).hasLaw.integral_comp hm.aestronglyMeasurable
  have hb := BypassFirstPopulationConversion.clipped_firstPS_bound (d := d) hr p hp hp' hLoad cap t
  rw [← ofReal_levelBound d] at hb
  have hh := ENNReal.toReal_le_of_le_ofReal (levelBound_nonneg d hLoad) hb
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => ClippedPopulation.clip_nonneg cap _))] at hh
  exact hi.trans_le hh

/-- Concrete stationary FIFO prefix recurrence. Its source laws, actual
PS-fed tail limit and stage rotation are proved rather than assumed. -/
theorem recurrence (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (n : ℕ) (hn : n + 1 ≤ k + 1) :
    prefixMean (ordinaryModel k hr hp hp' hLoad) (n + 1) ≤
      (∑ _v : Address (k + 1), ENNReal.ofReal (Hypercube.edgeBound rate p)) +
      prefixMean (ordinaryModel k hr hp hp' hLoad) n := by
  let P := (BypassPSLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw (k + 1) p)
  let M := ordinaryModel k hr hp hp' hLoad
  let R := rotatedModel k hr hp hp' hLoad
  have := BypassPSLayer.law_probability (Address (k + 1)) rate p hLoad
  let x (j : ℕ) (pair : BypassPSLayer.Sample (Address (k + 1)) × (Fin (k + 1) → TailCoupling.Marks (k + 1))) :=
    BypassFirstPopulationConversion.firstFIFO pair.1 (j : ℝ) +
      BypassPrefixAccounting.prefixPopulation (BypassFirstPopulationConversion.early pair.1) pair.2 (j : ℝ) n (by omega)
  let a (j : ℕ) (pair : BypassPSLayer.Sample (Address (k + 1)) × (Fin (k + 1) → TailCoupling.Marks (k + 1))) :=
    BypassFirstPopulationConversion.firstPS pair.1 (j : ℝ)
  let b (j : ℕ) (pair : BypassPSLayer.Sample (Address (k + 1)) × (Fin (k + 1) → TailCoupling.Marks (k + 1))) :=
    BypassPrefixAccounting.prefixPopulation (BypassFirstPopulationConversion.late pair.1) pair.2 (j : ℝ) n (by omega)
  let X (sample : R.base.Sample) := BypassWiredPhysicalObservations.population (n + 1) hn
    (BypassWiredPoissonFifoLimits.view (R.state 0 sample))
  let V (sample : M.base.Sample) := BypassPhysicalObservations.population n (show n ≤ k + 1 by omega)
    (BypassPoissonFifoLimits.view (M.state 0 sample))
  have hx (j : ℕ) : Measurable (x j) :=
    ((BypassFirstMeanComparison.measurable_firstFIFO (j : ℝ)).comp measurable_fst).add
      ((BypassOrdinaryHistory.measurable_prefix (j : ℝ) n (by omega)).comp
        ((BypassPSTailLimits.measurable_early.comp measurable_fst).prodMk measurable_snd))
  have ha (j : ℕ) : Measurable (a j) :=
    (BypassFirstPopulationConversion.measurable_firstPS (j : ℝ)).comp measurable_fst
  have hb (j : ℕ) : Measurable (b j) :=
    (BypassOrdinaryHistory.measurable_prefix (j : ℝ) n (by omega)).comp
      ((BypassPSTailLimits.measurable_late.comp measurable_fst).prodMk measurable_snd)
  have hX : Measurable X := (BypassWiredPhysicalObservations.measurable_population (n + 1) hn).comp
    (BypassWiredPoissonFifoLimits.measurable_view.comp (measurable_state R 0))
  have hV : Measurable V := (BypassPhysicalObservations.measurable_population n (by omega)).comp
    (BypassPoissonFifoLimits.measurable_view.comp (measurable_state M 0))
  have hOrder (j : ℕ) : ∀ᵐ pair ∂P, x j pair ≤ a j pair + b j pair := by
    have hg := (Measure.quasiMeasurePreserving_fst (μ := BypassPSLayer.law (Address (k + 1)) rate p)
      (ν := RatedButterfly.routingLaw (k + 1) p)).ae
      (BypassFirstPopulationConversion.ae_good (d := k + 1) hr p hp hp' hLoad (j : ℝ))
    have hm := (measurePreserving_snd (μ := BypassPSLayer.law (Address (k + 1)) rate p)).quasiMeasurePreserving.ae
      (BypassPSTailLimits.routing_infinite (k + 1) p hp hp')
    filter_upwards [hg, hm] with pair hgood hmarks
    exact BypassFirstPopulationConversion.prefix_comparison pair.1 pair.2 (j : ℝ) hgood hmarks n (by omega)
  have hLX (cap : NNReal) : Tendsto (fun j => ∫ pair, ClippedPopulation.clip cap (x j pair) ∂P) atTop
      (𝓝 (∫ sample, ClippedPopulation.clip cap (X sample) ∂R.base.measure)) := by
    have hh := BypassWiredPhysicalObservations.ordinary_limit k BypassPoissonBoundary.incomingStage
      hr hp hp' hLoad (n + 1) hn cap
    apply hh.congr'
    exact Eventually.of_forall (fun j => BypassFirstObservationTransport.integral_left_eq k hr p hp hp' hLoad (j : ℝ) n hn cap)
  have hLV (cap : NNReal) : Tendsto (fun j => ∫ pair, ClippedPopulation.clip cap (b j pair) ∂P) atTop
      (𝓝 (∫ sample, ClippedPopulation.clip cap (V sample) ∂M.base.measure)) :=
    BypassPSTailLimits.clipped_population_limit k hr hp hp' hLoad n (by omega) cap
  have hh := ClippedComparison.mean_le_uniform_add P R.base.measure M.base.measure x a b X V
    hx ha hb hX hV (levelBound (k + 1) rate p) (levelBound_nonneg (k + 1) hLoad)
    hOrder (fun cap j => uniform_root_bound hr hp hp' hLoad cap (j : ℝ)) hLX hLV
  change prefixMean R (n + 1) ≤ ENNReal.ofReal (levelBound (k + 1) rate p) + prefixMean M n at hh
  rw [ofReal_levelBound, rotated_mean_eq k hr hp hp' hLoad] at hh
  exact hh

theorem queue_means_equal (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (j : Fin (k + 1)) (v w : Address (k + 1)) :
    HypercubeMeanReduction.queueMean (ordinaryModel k hr hp hp' hLoad).base.measure
      ((ordinaryModel k hr hp hp' hLoad).state 0) j.val v =
    HypercubeMeanReduction.queueMean (ordinaryModel k hr hp hp' hLoad).base.measure
      ((ordinaryModel k hr hp hp' hLoad).state 0) j.val w := by
  let c : Address (k + 1) := fun i => Bool.xor (v i) (w i)
  have R := BypassWiredSymmetry.native (translation c) id id
    (fun s x => ButterflyAddressTranslation.flip_commute c x s) hr hp hp' hLoad k (by omega)
  have hh := queue_mean_eq R j.val v 0
  have he : translation c v = w := ButterflyAddressTranslation.transitive v w
  rw [he, BypassWiredSymmetry.id_reference] at hh
  exact hh.symm

theorem edge_bound_interior (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (edge : Hypercube.Edge (k + 1)) :
    (∫⁻ sample, FifoPopulationAccounting.countOfWork
      ((ordinaryModel k hr hp hp' hLoad).state 0 sample edge.2.val (edge.1, true))
      ∂(ordinaryModel k hr hp hp' hLoad).base.measure) ≤ ENNReal.ofReal (Hypercube.edgeBound rate p) := by
  exact HypercubeMeanReduction.edge_bound_of_prefix_recurrence _ _ (measurable_state _ 0)
    _ ENNReal.ofReal_ne_top (fun n hn => recurrence k hr hp hp' hLoad n (by omega))
      (queue_means_equal k hr hp hp' hLoad) edge

theorem node_bound_interior (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (node : Hypercube.Node (k + 1)) :
    (∫⁻ sample, ∑ bit : Fin (k + 1), FifoPopulationAccounting.countOfWork
      ((ordinaryModel k hr hp hp' hLoad).state 0 sample bit.val (node, true))
      ∂(ordinaryModel k hr hp hp' hLoad).base.measure) ≤ ENNReal.ofReal (Hypercube.nodeBound (k + 1) rate p) := by
  exact HypercubeMeanReduction.node_bound_of_prefix_recurrence _ _ (measurable_state _ 0)
    rate p hLoad (fun n hn => recurrence k hr hp hp' hLoad n (by omega))
      (queue_means_equal k hr hp hp' hLoad) node

end ButterflyQueues.BypassStationaryRecurrence
