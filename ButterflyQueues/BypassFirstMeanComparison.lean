module
public import ButterflyQueues.BypassFirstPopulationConversion
public import ButterflyQueues.BypassOrdinaryHistory
public import ButterflyQueues.RoutedPoissonLayerLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassFirstMeanComparison
open Butterfly TailCoupling FiniteCountingWindows BypassLayerAccounting BypassFirstPopulationConversion
variable {d : ℕ}

theorem firstFIFO_le_firstPS (sample : Sample d) (t : ℝ) (hg : Good sample t) :
    firstFIFO sample t ≤ firstPS sample t := by
  have hOut : inputCount (late sample) t ≤ inputCount (early sample) t := by
    apply Finset.sum_le_sum
    intro v _
    apply PacketCountAccounting.counts_antitone
    exact mergeArrivals_mono _ _ _ _ (fun _ => le_rfl) (hg v).2.2.2.1
  have hFinite : rootCount sample t ≠ ⊤ := by
    unfold rootCount
    apply ENNReal.sum_ne_top.mpr
    intro v _
    exact ENNReal.add_ne_top.mpr
      ⟨(NatMergePoints.left_count_finite (PoissonFutureStream.monotone _) (hg v).1 t).ne,
        (NatMergePoints.left_count_finite (PoissonFutureStream.monotone _) (hg v).2.1 t).ne⟩
  have hCount : inputCount (early sample) t ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite (by rw [← fifo_balance sample t hg]; exact le_add_of_nonneg_left bot_le)
  apply ENNReal.le_of_add_le_add_right hCount
  rw [fifo_balance sample t hg]
  exact (ps_upper_balance sample t hg).trans (add_le_add le_rfl hOut)

theorem measurable_firstFIFO (t : ℝ) : Measurable (fun sample : Sample d => firstFIFO sample t) := by
  apply Finset.measurable_sum
  intro v _
  apply FifoPopulationMeasurability.queue
  intro n
  exact (PoissonFutureStream.measurable_stream n).comp
    (LCFSCycles.measurable_arrivalProcess.comp (measurable_pi_apply (v, true)))

/-- The actual empty FIFO diagonal queues are bounded by the stationary
PS population at every time; straight transfers contribute nothing. -/
theorem firstFIFO_mean_le {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) (t : ℝ) :
    (∫⁻ sample, firstFIFO sample t ∂BypassPSLayer.law (Address d) rate p) ≤
      ∑ _v : Address d, ENNReal.ofReal (Hypercube.edgeBound rate p) := by
  exact (lintegral_mono_ae ((ae_good hr p hp hp' hLoad t).mono
    (fun sample hg => firstFIFO_le_firstPS sample t hg))).trans_eq
      (firstPS_mean hr p hp hp' hLoad t)

def portPopulation (t : ℝ) (points : (Address d × Bool) → Measure ℝ) : ENNReal :=
  ∑ v : Address d, FifoPopulationAccounting.population (PoissonFutureStream.stream (points (v, true))) t

theorem measurable_portPopulation (t : ℝ) : Measurable (@portPopulation d t) := by
  apply Finset.measurable_sum
  intro v _
  apply FifoPopulationMeasurability.queue
  intro n
  exact (PoissonFutureStream.measurable_stream n).comp (measurable_pi_apply (v, true))

/-- A reusable bound for any realization of the joint independent
Poisson port-input law. This is a source-law hypothesis, not a queue-mean
hypothesis, and imposes no stability condition on straight transfers. -/
theorem mean_le_of_port_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (points : Ω → (Address d × Bool) → Measure ℝ)
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (hPoints : MeasurePreserving points P (Measure.infinitePi
      (fun index : Address d × Bool => EquilibriumExponential.sourceLaw
        (RoutedPoissonSourceLaw.portRate rate p index.2)))) (t : ℝ) :
    (∫⁻ sample, portPopulation t (points sample) ∂P) ≤
      ∑ _v : Address d, ENNReal.ofReal (Hypercube.edgeBound rate p) := by
  have hPS : MeasurePreserving (BypassPSLayer.inputs (Address d))
      (BypassPSLayer.law (Address d) rate p) (Measure.infinitePi
        (fun index : Address d × Bool => EquilibriumExponential.sourceLaw
          (RoutedPoissonSourceLaw.portRate rate p index.2))) :=
    ⟨BypassPSLayer.measurable_inputs _, BypassPSLayer.input_joint_law _ rate p hLoad⟩
  calc
    _ = ∫⁻ points, portPopulation t points ∂Measure.infinitePi
        (fun index : Address d × Bool => EquilibriumExponential.sourceLaw
          (RoutedPoissonSourceLaw.portRate rate p index.2)) :=
      hPoints.lintegral_comp (measurable_portPopulation t)
    _ = ∫⁻ sample, firstFIFO sample t ∂BypassPSLayer.law (Address d) rate p :=
      (hPS.lintegral_comp (measurable_portPopulation t)).symm
    _ ≤ _ := firstFIFO_mean_le hr p hp hp' hLoad t

end ButterflyQueues.BypassFirstMeanComparison
