module
public import ButterflyQueues.PSAuxiliaryLayer
public import ButterflyQueues.ButterflyPoissonMerges
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSPoissonMerges
open Butterfly RoutedPoissonSourceLaw
variable {d : ℕ}

/-- The actual two incoming edges at the next level, after the first
level is run with the stationary unit-work PS queues. -/
def arrivals (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (sources : PSAuxiliaryLayer.Sample (Address d)) : Address d → Measure ℝ :=
  ButterflyPoissonMerges.merge stage (PSAuxiliaryLayer.outputs (Address d) rate p sources)

theorem measurable_arrivals (stage : Fin d) (rate : NNReal) (p : unitInterval) :
    Measurable (arrivals stage rate p) :=
  (ButterflyPoissonMerges.measurable_merge stage).comp
    (PSAuxiliaryLayer.measurable_outputs (Address d) rate p)

/-- Each switch merges precisely its straight and crossed incoming ports. -/
theorem arrivals_eq (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (sources : PSAuxiliaryLayer.Sample (Address d)) (address : Address d) :
    arrivals stage rate p sources address =
      PSAuxiliarySwitch.outputs (sources address) false +
        PSAuxiliarySwitch.outputs (sources (flipBit stage address)) true :=
  ButterflyPoissonMerges.merge_eq stage _ address

/-- The entire next level receives the original independent Poisson
source law. Both deterministic routing endpoints and zero traffic are included. -/
theorem arrivals_joint_law (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (PSAuxiliaryLayer.law (Address d) rate p).map (arrivals stage rate p) =
      Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate) := by
  change (PSAuxiliaryLayer.law (Address d) rate p).map
    (ButterflyPoissonMerges.merge stage ∘ PSAuxiliaryLayer.outputs (Address d) rate p) = _
  rw [← Measure.map_map (ButterflyPoissonMerges.measurable_merge stage)
    (PSAuxiliaryLayer.measurable_outputs (Address d) rate p),
    PSAuxiliaryLayer.output_joint_law (Address d) rate p hLoad,
    ButterflyPoissonMerges.reference_joint_law]

theorem arrivals_preserving (stage : Fin d) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (arrivals stage rate p) (PSAuxiliaryLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) :=
  ⟨measurable_arrivals stage rate p, arrivals_joint_law stage rate p hLoad⟩
end ButterflyQueues.PSPoissonMerges
