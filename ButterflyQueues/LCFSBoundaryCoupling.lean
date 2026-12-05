module
public import ButterflyQueues.LCFSMergedTails
public import ButterflyQueues.PoissonFutureRate
public import ButterflyQueues.ButterflyComponentLaws
public import ButterflyQueues.QueueStateCoupling
public import ButterflyQueues.FiniteQueueMeasurability
public import ButterflyQueues.RatedButterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.LCFSBoundaryCoupling
open Butterfly ButterflyDecomposition TailCoupling
variable {d : ℕ}

/-- Each port starts with its first nonnegative arrival in the original
decoded source; the two actual chronological output streams are merged. -/
def finiteInputs (stage : Fin d) (sources : LCFSRoutedLayer.Sample (Address d)) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (LCFSStationaryTails.replay (LCFSMergedTails.leftInput v sources) 1)
    (LCFSStationaryTails.replay (LCFSMergedTails.rightInput stage v sources) 1)

def referenceInputs (stage : Fin d) (rate : ℝ≥0) (p : unitInterval)
    (sources : LCFSRoutedLayer.Sample (Address d)) (v : Address d) : ℕ → ℝ :=
  PoissonFutureStream.stream (ButterflyPoissonMerges.arrivals stage rate p sources v)

def componentInputs (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : ℝ≥0) (p : unitInterval)
    (sources : LCFSRoutedLayer.Sample (Address d)) :
    TailCoupling.Inputs (d - 1) × TailCoupling.Inputs (d - 1) :=
  (fun v => finiteInputs stage sources (assemble fixed v),
    fun v => referenceInputs stage rate p sources (assemble fixed v))

theorem measurable_finiteInputs (stage : Fin d) (v : Address d) (n : ℕ) :
    Measurable (fun sources => finiteInputs stage sources v n) := by
  have hL : Measurable (LCFSMergedTails.leftInput v) :=
    (RoutedPoissonWindows.measurable_input false).comp (measurable_pi_apply v)
  have hR : Measurable (LCFSMergedTails.rightInput stage v) :=
    (RoutedPoissonWindows.measurable_input true).comp (measurable_pi_apply (flipBit stage v))
  exact TailCoupling.measurable_merge _ _
    (fun k => (LCFSStationaryTails.measurable_replay 1 k).comp hL)
    (fun k => (LCFSStationaryTails.measurable_replay 1 k).comp hR) n

theorem measurable_referenceInputs (stage : Fin d) (rate : ℝ≥0) (p : unitInterval) (v : Address d) (n : ℕ) :
    Measurable (fun sources => referenceInputs stage rate p sources v n) :=
  (PoissonFutureStream.measurable_stream n).comp
    ((measurable_pi_apply v).comp (ButterflyPoissonMerges.measurable_arrivals stage rate p))

/-- The complete downstream coupling hypotheses are proved for the
actual converted boundary: common output tails and the original mean gap. -/
theorem ae_good_components (stage : Fin d) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂LCFSRoutedLayer.law (Address d) rate p,
      ∀ fixed : Component d 1 (d - 1),
        TailCoupling.Good (componentInputs stage fixed rate p sources) (rate : ℝ)⁻¹ := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hJoint : MeasurePreserving (ButterflyPoissonMerges.arrivals stage rate p)
      (LCFSRoutedLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) :=
    ⟨ButterflyPoissonMerges.measurable_arrivals stage rate p,
      ButterflyPoissonMerges.arrivals_joint_law stage hr p hLoad⟩
  have hTail := ae_all_iff.mpr (fun v : Address d =>
    LCFSMergedTails.butterfly_reference_merge stage v hr p hp hp' hLoad)
  have hMeans : ∀ᵐ sources ∂LCFSRoutedLayer.law (Address d) rate p, ∀ v : Address d,
      Tendsto (fun n : ℕ => referenceInputs stage rate p sources v n / (n : ℝ))
        atTop (𝓝 (rate : ℝ)⁻¹) := by
    apply ae_all_iff.mpr
    intro v
    exact ((measurePreserving_eval_infinitePi
      (fun _ : Address d => EquilibriumExponential.sourceLaw rate) v).comp hJoint).quasiMeasurePreserving.ae
        (PoissonFutureRate.ae_average hr)
  filter_upwards [hTail, hMeans] with sources ht hm
  intro fixed v
  exact ⟨ht (assemble fixed v) 1 1,
    PoissonFutureRate.average_of_equivalent (ht (assemble fixed v) 1 1) _ (hm (assemble fixed v))⟩

/-- The actual boundary alignment retains the original independent iid
local-arrival routing law, jointly with the entire upstream source. -/
theorem routing_preserving (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving
      (fun pair : LCFSRoutedLayer.Sample (Address d) × (Address (d - 1) → ℤ → Bool) =>
        (pair.1, StationaryRouting.shiftFamily pair.2 (fun v =>
          ((alignment ((componentInputs stage fixed rate p pair.1).1 v)
            ((componentInputs stage fixed rate p pair.1).2 v)).1 : ℤ) -
          ((alignment ((componentInputs stage fixed rate p pair.1).1 v)
            ((componentInputs stage fixed rate p pair.1).2 v)).2 : ℤ))))
      ((LCFSRoutedLayer.law (Address d) rate p).prod (QueueInput.routingInputLaw (Address (d - 1)) p))
      ((LCFSRoutedLayer.law (Address d) rate p).prod (QueueInput.routingInputLaw (Address (d - 1)) p)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  exact TailCoupling.aligned_routing_preserving p
    (fun sources => (componentInputs stage fixed rate p sources).1)
    (fun sources => (componentInputs stage fixed rate p sources).2)
    (fun v n => measurable_finiteInputs stage (assemble fixed v) n)
    (fun v n => measurable_referenceInputs stage rate p (assemble fixed v) n)

/-- Physical workload agreement propagates through every queue of a
smaller FIFO butterfly fed by the actual converted LCFS boundary. -/
theorem ae_network_workload (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → TailCoupling.InitialLayer (d - 1)) :
    ∀ᵐ pair ∂(LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      ∀ᶠ t : ℝ in atTop, ∀ arc : Arc (d - 1),
        networkWorkload (d - 1) first second pair.2
          (componentInputs stage fixed rate p pair.1) false t arc =
        networkWorkload (d - 1) first second pair.2
          (componentInputs stage fixed rate p pair.1) true t arc := by
  have hg := (Measure.quasiMeasurePreserving_fst
    (μ := LCFSRoutedLayer.law (Address d) rate p)
    (ν := RatedButterfly.routingLaw (d - 1) p)).ae (ae_good_components stage hr p hp hp' hLoad)
  have hm := (Measure.quasiMeasurePreserving_snd
    (μ := LCFSRoutedLayer.law (Address d) rate p)
    (ν := RatedButterfly.routingLaw (d - 1) p)).ae (RatedButterfly.ae_all_stages_good (d - 1) p)
  have hMean : max (p : ℝ) (1 - (p : ℝ)) < (rate : ℝ)⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ (show (0 : ℝ) < rate from hr)).mpr
    simpa only [one_mul, mul_comm] using hLoad
  filter_upwards [hg, hm] with pair hGood hMarks
  apply networkWorkload_eventually_eq (d - 1) first second pair.2
    (componentInputs stage fixed rate p pair.1) (rate : ℝ)⁻¹ (p : ℝ) hp hp' hMean (hGood fixed)
  intro s v port
  convert (hMarks s v).2.1 port using 1
  cases port <;> rfl
end ButterflyQueues.LCFSBoundaryCoupling
