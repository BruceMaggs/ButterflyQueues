module
public import ButterflyQueues.BypassPrefixAccounting
public import ButterflyQueues.BypassPSLayer
public import ButterflyQueues.BypassPoissonBoundary
public import ButterflyQueues.PSFirstPrefixConversion
public import ButterflyQueues.PSFirstExpectation
public import ButterflyQueues.HypercubeQueueBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.BypassFirstPopulationConversion
open Butterfly TailCoupling FiniteCountingWindows BypassLayerAccounting
variable {d : ℕ}
abbrev Sample (d : ℕ) := BypassPSLayer.Sample (Address d)

def early (sample : Sample d) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (PSStationaryTails.arrival (sample (v, false)))
    (PSStationaryTails.fifo (sample (v, true)))

def late (sample : Sample d) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (PSStationaryTails.arrival (sample (v, false)))
    (PSStationaryTails.replay (sample (v, true)))

def firstFIFO (sample : Sample d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, FifoPopulationAccounting.population (PSStationaryTails.arrival (sample (v, true))) t

def firstPS (sample : Sample d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, ((PSJointQueue.pathState t (sample (v, true))).length : ENNReal)

def rootCount (sample : Sample d) (t : ℝ) : ENNReal :=
  ∑ v : Address d, (natMeasure (PSStationaryTails.arrival (sample (v, false))) (Iic t) +
    natMeasure (PSStationaryTails.arrival (sample (v, true))) (Iic t))

def Good (sample : Sample d) (t : ℝ) : Prop :=
  ∀ v : Address d, Tendsto (PSStationaryTails.arrival (sample (v, false))) atTop atTop ∧
    PSFirstPrefixConversion.Good t (sample (v, true))

theorem early_regular (sample : Sample d) (t : ℝ) (hg : Good sample t) : Regular (early sample) := by
  intro v
  exact ⟨mergeArrivals_monotone _ _ (PoissonFutureStream.monotone _) (TailCoupling.departure_monotone _ 0),
    NatMergePoints.future (PoissonFutureStream.monotone _) (TailCoupling.departure_monotone _ 0)
      (hg v).1 (FifoLayerAccounting.deadline_future _)⟩

theorem late_regular (sample : Sample d) (t : ℝ) (hg : Good sample t) : Regular (late sample) := by
  intro v
  exact ⟨mergeArrivals_monotone _ _ (PoissonFutureStream.monotone _) (PSStationaryTails.monotone_replay _),
    NatMergePoints.future (PoissonFutureStream.monotone _) (PSStationaryTails.monotone_replay _)
      (hg v).1 (hg v).2.2.1⟩

theorem fifo_balance (sample : Sample d) (t : ℝ) (hg : Good sample t) :
    firstFIFO sample t + inputCount (early sample) t = rootCount sample t := by
  unfold firstFIFO inputCount rootCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [show natMeasure (early sample v) (Iic t) =
      natMeasure (PSStationaryTails.arrival (sample (v, false))) (Iic t) +
        natMeasure (PSStationaryTails.fifo (sample (v, true))) (Iic t) from
    NatMergePoints.counts_eq (PoissonFutureStream.monotone _) (TailCoupling.departure_monotone _ 0)
      (hg v).1 (FifoLayerAccounting.deadline_future _) t]
  rw [add_left_comm]
  unfold PSStationaryTails.fifo
  rw [FifoPopulationAccounting.conservation]

theorem ps_upper_balance (sample : Sample d) (t : ℝ) (hg : Good sample t) :
    rootCount sample t ≤ firstPS sample t + inputCount (late sample) t := by
  unfold firstPS inputCount rootCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  rw [show natMeasure (late sample v) (Iic t) =
      natMeasure (PSStationaryTails.arrival (sample (v, false))) (Iic t) +
        natMeasure (PSStationaryTails.replay (sample (v, true))) (Iic t) from
    NatMergePoints.counts_eq (PoissonFutureStream.monotone _) (PSStationaryTails.monotone_replay _)
      (hg v).1 (hg v).2.2.1 t]
  have hh := add_le_add (le_refl (natMeasure (PSStationaryTails.arrival (sample (v, false))) (Iic t)))
    (hg v).2.2.2.2
  simpa only [add_assoc, add_comm, add_left_comm] using hh

theorem prefix_comparison (sample : Sample d) (marks : Fin d → Marks d) (t : ℝ)
    (hg : Good sample t) (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (n : ℕ) (hn : n ≤ d) :
    firstFIFO sample t + BypassPrefixAccounting.prefixPopulation (early sample) marks t n hn ≤
      firstPS sample t + BypassPrefixAccounting.prefixPopulation (late sample) marks t n hn := by
  have hOrder (v : Address d) (k : ℕ) : early sample v k ≤ late sample v k :=
    mergeArrivals_mono _ _ _ _ (fun _ => le_rfl) (hg v).2.2.2.1 k
  have hf : rootCount sample t ≠ ⊤ := by
    unfold rootCount
    apply ENNReal.sum_ne_top.mpr
    intro v hv
    exact ENNReal.add_ne_top.mpr
      ⟨(NatMergePoints.left_count_finite (PoissonFutureStream.monotone _) (hg v).1 t).ne,
        (NatMergePoints.left_count_finite (PoissonFutureStream.monotone _) (hg v).2.1 t).ne⟩
  exact BypassPrefixAccounting.prefix_conversion_upper _ _ _ (early_regular sample t hg) (late_regular sample t hg)
    hInfinite hOrder t n hn _ _ _ (fifo_balance sample t hg) (ps_upper_balance sample t hg) hf

theorem diagonal_preserving {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) (v : Address d) :
    MeasurePreserving (fun sample : Sample d => sample (v, true)) (BypassPSLayer.law (Address d) rate p)
      (PSCycles.pathLaw (RoutedPoissonSourceLaw.portRate rate p true)) := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (BypassPSLayer.portLaw rate p index.2) :=
    fun index => BypassPSLayer.portLaw_probability rate p hLoad index.2
  have hh : MeasurePreserving (fun sample : Sample d => sample (v, true))
      (BypassPSLayer.law (Address d) rate p) (BypassPSLayer.portLaw rate p true) :=
    measurePreserving_eval_infinitePi (fun index : Address d × Bool => BypassPSLayer.portLaw rate p index.2) (v, true)
  have he : BypassPSLayer.portLaw rate p true = PSCycles.pathLaw (RoutedPoissonSourceLaw.portRate rate p true) := by
    simp only [BypassPSLayer.portLaw, ite_true, PSStablePaths.law,
      ite_eq_right (ne_of_gt (BypassPoissonBoundary.port_positive hr hp hp' true))]
  rw [he] at hh
  exact hh

theorem ae_good {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) (t : ℝ) :
    ∀ᵐ sample ∂BypassPSLayer.law (Address d) rate p, Good sample t := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (BypassPSLayer.portLaw rate p index.2) :=
    fun index => BypassPSLayer.portLaw_probability rate p hLoad index.2
  unfold Good
  rw [ae_all_iff]
  intro v
  have hl := (BypassPSLayer.input_preserving rate p hLoad false).comp
    (measurePreserving_eval_infinitePi (fun index : Address d × Bool => BypassPSLayer.portLaw rate p index.2) (v, false))
  exact (hl.quasiMeasurePreserving.ae
    (PoissonFutureStream.ae_future (BypassPoissonBoundary.port_positive hr hp hp' false))).and
      ((diagonal_preserving hr p hp hp' hLoad v).quasiMeasurePreserving.ae
        (PSFirstPrefixConversion.ae_good (BypassPoissonBoundary.port_positive hr hp hp' true)
          (by rwa [BypassPSLayer.diagonal_rate]) t))

theorem measurable_firstPS (t : ℝ) : Measurable (fun sample : Sample d => firstPS sample t) := by
  change Measurable (fun sample : Sample d => ∑ v : Address d, PSFirstExpectation.count t (sample (v, true)))
  exact Finset.measurable_sum _ (fun v _ =>
    (PSFirstExpectation.measurable_count t).comp (measurable_pi_apply (v, true)))

/-- The comparison level has only diagonal queues. Its stationary mean
is the number of rows times λp/(1−λp), with no straight-load term. -/
theorem firstPS_mean {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) (t : ℝ) :
    (∫⁻ sample, firstPS sample t ∂BypassPSLayer.law (Address d) rate p) =
      ∑ _v : Address d, ENNReal.ofReal (Hypercube.edgeBound rate p) := by
  change (∫⁻ sample, ∑ v : Address d, PSFirstExpectation.count t (sample (v, true))
    ∂BypassPSLayer.law (Address d) rate p) = _
  rw [lintegral_finsetSum' (μ := BypassPSLayer.law (Address d) rate p) Finset.univ
    (f := fun (v : Address d) (sample : Sample d) => PSFirstExpectation.count t (sample (v, true))) (fun v _ =>
    ((PSFirstExpectation.measurable_count t).comp (measurable_pi_apply (v, true))).aemeasurable)]
  apply Finset.sum_congr rfl
  intro v hv
  have hρ := BypassPoissonBoundary.port_positive hr hp hp' true
  have hlρ : (RoutedPoissonSourceLaw.portRate rate p true : ℝ) < 1 := by
    rwa [BypassPSLayer.diagonal_rate]
  calc
    _ = ∫⁻ path, PSFirstExpectation.count t path
        ∂PSCycles.pathLaw (RoutedPoissonSourceLaw.portRate rate p true) :=
      (diagonal_preserving hr p hp hp' hLoad v).lintegral_comp (PSFirstExpectation.measurable_count t)
    _ = ∫⁻ path, PSFirstExpectation.count 0 path
        ∂PSCycles.pathLaw (RoutedPoissonSourceLaw.portRate rate p true) :=
      (PSFirstExpectation.count_identDistrib hρ hlρ t).lintegral_eq
    _ = _ := by
      change (∫⁻ path, ((PSJointQueue.pathState 0 path).length : ENNReal)
        ∂PSCycles.pathLaw (RoutedPoissonSourceLaw.portRate rate p true)) = _
      rw [PSPopulationMean.population_lintegral hρ hlρ]
      simp only [Hypercube.edgeBound, BypassPSLayer.diagonal_rate]

theorem clipped_firstPS_bound {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) (cap : NNReal) (t : ℝ) :
    ENNReal.ofReal (∫ sample, ClippedPopulation.clip cap (firstPS sample t)
      ∂BypassPSLayer.law (Address d) rate p) ≤
      ∑ _v : Address d, ENNReal.ofReal (Hypercube.edgeBound rate p) := by
  have := BypassPSLayer.law_probability (Address d) rate p hLoad
  exact (ClippedComparison.clip_mean_le_mean _ cap (measurable_firstPS t)).trans_eq
    (firstPS_mean hr p hp hp' hLoad t)

end ButterflyQueues.BypassFirstPopulationConversion
