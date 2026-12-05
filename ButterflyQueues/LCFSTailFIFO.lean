module
public import ButterflyQueues.LCFSTailComponents
public import ButterflyQueues.BilateralButterflyConstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSTailFIFO
open Butterfly ButterflyDecomposition
variable {d : ℕ}

abbrev Routing (d : ℕ) := Fin (d - 1) → Address (d - 1) → ℤ → Bool
abbrev Sample (d : ℕ) := LCFSTailComponents.Sample d × Routing d

def law (d : ℕ) (rate : ℝ≥0) (p : unitInterval) : Measure (Sample d) :=
  (LCFSTailComponents.law d rate p).prod (RatedButterfly.routingLaw (d - 1) p)

def input (hd : 0 < d) (fixed : Component d 1 (d - 1)) (rate : ℝ≥0) (p : unitInterval)
    (pair : Sample d) := (LCFSTailComponents.sources hd fixed rate p pair.1, pair.2)

/-- The actual component boundary, together with all fresh deeper
local-arrival routing choices, has the original complete FIFO input law. -/
theorem input_preserving (hd : 0 < d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (input hd fixed rate p) (law d rate p)
      (BilateralButterflyConstruction.law (d - 1) rate p) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSTailComponents.law d rate p) := by
    unfold LCFSTailComponents.law LCFSRoutedLayer.law
    infer_instance
  exact (LCFSTailComponents.sources_preserving hd fixed hr p hLoad).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (d - 1) p))

/-- The existing physical FIFO construction applies on the actual
merged LCFS boundary. Its stability premises are proved from the load bound. -/
theorem ae_construction (hd : 0 < d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂law d rate p, Nonempty
      (BilateralButterflyConstruction.Construction hr hp hp' hLoad
        (LCFSTailComponents.sources hd fixed rate p pair.1) pair.2) :=
  (input_preserving hd fixed hr p hLoad).quasiMeasurePreserving.ae
    (BilateralButterflyConstruction.ae_construction (d - 1) hr p hp hp' hLoad)

/-- The FIFO component's incoming point measures are the actual
merged LCFS outputs on this same sample, jointly with its physical construction. -/
theorem ae_construction_and_arrivals (hd : 0 < d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂law d rate p,
      Nonempty (BilateralButterflyConstruction.Construction hr hp hp' hLoad
        (LCFSTailComponents.sources hd fixed rate p pair.1) pair.2) ∧
      ∀ v : Address (d - 1),
        BilateralRenewal.state
          (StationaryFirstLevel.gaps (LCFSTailComponents.sources hd fixed rate p pair.1 v).1,
            (LCFSTailComponents.sources hd fixed rate p pair.1 v).2) =
          ButterflyPoissonMerges.arrivals ⟨0, hd⟩ rate p pair.1.1 (assemble fixed v) := by
  have hArr := (Measure.quasiMeasurePreserving_fst
    (μ := LCFSTailComponents.law d rate p)
    (ν := RatedButterfly.routingLaw (d - 1) p)).ae
      (LCFSTailComponents.same_arrivals hd fixed hr p hLoad)
  filter_upwards [ae_construction hd fixed hr p hp hp' hLoad, hArr] with pair hc ha
  exact ⟨hc, ha⟩
end ButterflyQueues.LCFSTailFIFO
