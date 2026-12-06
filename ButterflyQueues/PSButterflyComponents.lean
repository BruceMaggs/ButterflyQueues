module
public import ButterflyQueues.PSPoissonMerges
public import ButterflyQueues.ButterflyComponentLaws
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSButterflyComponents
open Butterfly ButterflyDecomposition
variable {d k : ℕ}

def sources (stage : Fin d) (fixed : Component d 1 k) (rate : NNReal) (p : unitInterval)
    (sample : PSAuxiliaryLayer.Sample (Address d)) : Address k → Measure ℝ :=
  ButterflyComponentLaws.restrictSources fixed (PSPoissonMerges.arrivals stage rate p sample)

/-- Each component of the downstream butterfly has the original iid
Poisson source family after conversion of the preceding level to PS. -/
theorem sources_preserving (stage : Fin d) (fixed : Component d 1 k) (hk : 1 + k ≤ d)
    (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (sources stage fixed rate p) (PSAuxiliaryLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address k => EquilibriumExponential.sourceLaw rate)) :=
  by
    have := EquilibriumExponential.sourceLaw_probability rate
    exact (ButterflyComponentLaws.source_law hk fixed (EquilibriumExponential.sourceLaw rate)).comp
      (PSPoissonMerges.arrivals_preserving stage rate p hLoad)

/-- Independent downstream routing marks retain their entire law jointly
with the component's PS-generated boundary sources. -/
theorem input_routing_preserving {R : Type*} [MeasurableSpace R]
    (stage : Fin d) (fixed : Component d 1 k) (hk : 1 + k ≤ d)
    (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (routingLaw : Measure R) [IsProbabilityMeasure routingLaw] :
    MeasurePreserving
      (fun pair : PSAuxiliaryLayer.Sample (Address d) × R => (sources stage fixed rate p pair.1, pair.2))
      ((PSAuxiliaryLayer.law (Address d) rate p).prod routingLaw)
      ((Measure.infinitePi (fun _ : Address k => EquilibriumExponential.sourceLaw rate)).prod routingLaw) :=
  by
    have := PSAuxiliarySwitch.law_probability rate p hLoad
    have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
      unfold PSAuxiliaryLayer.law
      infer_instance
    exact (sources_preserving stage fixed hk rate p hLoad).prod (MeasurePreserving.id routingLaw)

/-- Consequently every measurable nonnegative observation of the
downstream FIFO component has exactly its original Poisson-input mean. -/
theorem observation_mean {R : Type*} [MeasurableSpace R]
    (stage : Fin d) (fixed : Component d 1 k) (hk : 1 + k ≤ d)
    (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (routingLaw : Measure R) [IsProbabilityMeasure routingLaw]
    (f : (Address k → Measure ℝ) × R → ENNReal) (hf : Measurable f) :
    (∫⁻ pair, f (sources stage fixed rate p pair.1, pair.2)
      ∂(PSAuxiliaryLayer.law (Address d) rate p).prod routingLaw) =
    ∫⁻ pair, f pair
      ∂(Measure.infinitePi (fun _ : Address k => EquilibriumExponential.sourceLaw rate)).prod routingLaw :=
  (input_routing_preserving stage fixed hk rate p hLoad routingLaw).lintegral_comp hf
end ButterflyQueues.PSButterflyComponents
