module
public import ButterflyQueues.PSMergedTails
public import ButterflyQueues.PSPoissonMerges
public import ButterflyQueues.PoissonFutureRate
public import ButterflyQueues.ButterflyComponentLaws
public import ButterflyQueues.QueueStateCoupling
public import ButterflyQueues.RatedButterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace ButterflyQueues.PSBoundaryCoupling
open Butterfly ButterflyDecomposition TailCoupling RoutedPoissonSourceLaw
variable {d : ℕ}

theorem port_rate_pos {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (port : Bool) : 0 < portRate rate p port := by
  change (0 : ℝ) < (portRate rate p port : ℝ)
  rw [portRate, PoissonColourCounts.routing_rate]
  cases port
  · exact mul_pos hr (sub_pos.mpr hp')
  · exact mul_pos hr hp

theorem port_preserving (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (v : Address d) (port : Bool) (hPos : 0 < portRate rate p port) :
    MeasurePreserving (fun sample : PSAuxiliaryLayer.Sample (Address d) => sample v port)
      (PSAuxiliaryLayer.law (Address d) rate p) (PSCycles.pathLaw (portRate rate p port)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  letI : ∀ port, IsProbabilityMeasure (PSStablePaths.law (portRate rate p port)) :=
    fun port => PSStablePaths.law_probability _ (PSAuxiliarySwitch.port_load rate p hLoad port)
  have hv : MeasurePreserving (fun sample : PSAuxiliaryLayer.Sample (Address d) => sample v)
      (PSAuxiliaryLayer.law (Address d) rate p) (PSAuxiliarySwitch.law rate p) :=
    measurePreserving_eval_infinitePi _ v
  have hb : MeasurePreserving (fun sample : PSAuxiliarySwitch.Sample => sample port)
      (PSAuxiliarySwitch.law rate p) (PSStablePaths.law (portRate rate p port)) :=
    measurePreserving_eval_infinitePi _ port
  simpa only [Function.comp_def, PSStablePaths.law, ite_eq_right (ne_of_gt hPos)] using hb.comp hv

def finiteInputs (stage : Fin d) (sample : PSAuxiliaryLayer.Sample (Address d)) (v : Address d) : ℕ → ℝ :=
  mergeArrivals (PSStationaryTails.replay (sample v false))
    (PSStationaryTails.replay (sample (flipBit stage v) true))

def referenceInputs (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (sample : PSAuxiliaryLayer.Sample (Address d)) (v : Address d) : ℕ → ℝ :=
  PoissonFutureStream.stream (PSPoissonMerges.arrivals stage rate p sample v)

def componentInputs (stage : Fin d) (fixed : Component d 1 (d - 1)) (rate : NNReal) (p : unitInterval)
    (sample : PSAuxiliaryLayer.Sample (Address d)) : Inputs (d - 1) × Inputs (d - 1) :=
  (fun v => finiteInputs stage sample (assemble fixed v),
    fun v => referenceInputs stage rate p sample (assemble fixed v))

theorem measurable_finiteInputs (stage : Fin d) (v : Address d) (n : ℕ) :
    Measurable (fun sample => finiteInputs stage sample v n) :=
  TailCoupling.measurable_merge _ _
    (fun k => (PSStationaryTails.measurable_replay k).comp
      ((measurable_pi_apply false).comp (measurable_pi_apply v)))
    (fun k => (PSStationaryTails.measurable_replay k).comp
      ((measurable_pi_apply true).comp (measurable_pi_apply (flipBit stage v)))) n

theorem measurable_referenceInputs (stage : Fin d) (rate : NNReal) (p : unitInterval) (v : Address d) (n : ℕ) :
    Measurable (fun sample => referenceInputs stage rate p sample v n) :=
  (PoissonFutureStream.measurable_stream n).comp
    ((measurable_pi_apply v).comp (PSPoissonMerges.measurable_arrivals stage rate p))

theorem ae_equivalent (stage : Fin d) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (v : Address d) :
    ∀ᵐ sample ∂PSAuxiliaryLayer.law (Address d) rate p,
      Equivalent (finiteInputs stage sample v) (referenceInputs stage rate p sample v) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hPos (port : Bool) : 0 < portRate rate p port := port_rate_pos hr p hp hp' port
  have hJoint := PSPoissonMerges.arrivals_preserving stage rate p hLoad
  have hMerge := (measurePreserving_eval_infinitePi
    (fun _ : Address d => EquilibriumExponential.sourceLaw rate) v).comp hJoint
  have hM : MeasurePreserving
      (fun sample : PSAuxiliaryLayer.Sample (Address d) =>
        LCFSCycles.departureProcess (sample v false) +
          LCFSCycles.departureProcess (sample (flipBit stage v) true))
      (PSAuxiliaryLayer.law (Address d) rate p) (EquilibriumExponential.sourceLaw rate) := by
    have he : (fun sample : PSAuxiliaryLayer.Sample (Address d) =>
        LCFSCycles.departureProcess (sample v false) +
          LCFSCycles.departureProcess (sample (flipBit stage v) true)) =
        (fun sample => PSPoissonMerges.arrivals stage rate p sample v) := by
      funext sample
      exact (PSPoissonMerges.arrivals_eq stage rate p sample v).symm
    rw [he]
    exact hMerge
  have h := PSMergedTails.ae_reference_merge (hPos false) (hPos true) hr
    (PSAuxiliarySwitch.port_load rate p hLoad false) (PSAuxiliarySwitch.port_load rate p hLoad true)
    (fun sample : PSAuxiliaryLayer.Sample (Address d) => sample v false) (fun sample => sample (flipBit stage v) true)
    (port_preserving rate p hLoad v false (hPos false))
    (port_preserving rate p hLoad (flipBit stage v) true (hPos true)) hM
  filter_upwards [h] with sample hs
  simpa only [finiteInputs, referenceInputs, PSPoissonMerges.arrivals_eq, PSAuxiliarySwitch.outputs] using hs

/-- All hypotheses of the existing downstream finite-tail coupling are
proved for the actual PS boundary and its original Poisson mean gap. -/
theorem ae_good_components (stage : Fin d) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sample ∂PSAuxiliaryLayer.law (Address d) rate p,
      ∀ fixed : Component d 1 (d - 1), Good (componentInputs stage fixed rate p sample) (rate : ℝ)⁻¹ := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hJoint := PSPoissonMerges.arrivals_preserving stage rate p hLoad
  have hTail := ae_all_iff.mpr (fun v : Address d => ae_equivalent stage hr p hp hp' hLoad v)
  have hMeans : ∀ᵐ sample ∂PSAuxiliaryLayer.law (Address d) rate p, ∀ v : Address d,
      Tendsto (fun n : ℕ => referenceInputs stage rate p sample v n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) := by
    apply ae_all_iff.mpr
    intro v
    exact ((measurePreserving_eval_infinitePi
      (fun _ : Address d => EquilibriumExponential.sourceLaw rate) v).comp hJoint).quasiMeasurePreserving.ae
        (PoissonFutureRate.ae_average hr)
  filter_upwards [hTail, hMeans] with sample ht hm
  intro fixed v
  exact ⟨ht (assemble fixed v),
    PoissonFutureRate.average_of_equivalent (ht (assemble fixed v)) _ (hm (assemble fixed v))⟩
theorem ae_network_workload (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (first second : Fin (d - 1) → TailCoupling.InitialLayer (d - 1)) :
    ∀ᵐ pair ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p),
      ∀ᶠ t : ℝ in atTop, ∀ arc : Arc (d - 1),
        networkWorkload (d - 1) first second pair.2
          (componentInputs stage fixed rate p pair.1) false t arc =
        networkWorkload (d - 1) first second pair.2
          (componentInputs stage fixed rate p pair.1) true t arc := by
  have hg := (Measure.quasiMeasurePreserving_fst
    (μ := PSAuxiliaryLayer.law (Address d) rate p)
    (ν := RatedButterfly.routingLaw (d - 1) p)).ae (ae_good_components stage hr p hp hp' hLoad)
  have hm := (Measure.quasiMeasurePreserving_snd
    (μ := PSAuxiliaryLayer.law (Address d) rate p)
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
end ButterflyQueues.PSBoundaryCoupling
