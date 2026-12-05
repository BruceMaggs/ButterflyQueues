module
public import ButterflyQueues.LCFSTailBoundary
public import ButterflyQueues.ButterflyComponentLaws
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSTailComponents
open Butterfly ButterflyDecomposition
variable {d : ℕ}
abbrev Sample (d : ℕ) := LCFSRoutedLayer.Sample (Address d) × (Address d → ℤ → Bool)

def law (d : ℕ) (rate : ℝ≥0) (p : unitInterval) : Measure (Sample d) :=
  (LCFSRoutedLayer.law (Address d) rate p).prod (QueueInput.routingInputLaw (Address d) p)

def sources (hd : 0 < d) (fixed : Component d 1 (d - 1)) (rate : ℝ≥0) (p : unitInterval)
    (pair : Sample d) : LCFSRoutedLayer.Sample (Address (d - 1)) :=
  ButterflyComponentLaws.restrictSources fixed (LCFSTailBoundary.sources ⟨0, hd⟩ rate p pair)

/-- The actual marked arrival boundary of each smaller butterfly has
the original iid Poisson-source/routing law after first-level conversion. -/
theorem sources_preserving (hd : 0 < d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (sources hd fixed rate p) (law d rate p)
      (LCFSRoutedLayer.law (Address (d - 1)) rate p) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  exact (ButterflyComponentLaws.source_law (show 1 + (d - 1) ≤ d by omega) fixed
    (FirstLevelDepartureStreams.samplingLaw rate p)).comp
      (LCFSTailBoundary.sources_preserving ⟨0, hd⟩ hr p hLoad)

/-- Distinct tail components receive independent marked source tuples;
the independence follows from the actual construction and decomposition. -/
theorem sources_independent (hd : 0 < d) (left right : Component d 1 (d - 1)) (hne : left ≠ right)
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    IndepFun (sources hd left rate p) (sources hd right rate p) (law d rate p) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (law d rate p) := by
    unfold law LCFSRoutedLayer.law
    infer_instance
  have hBound : 1 + (d - 1) ≤ d := by omega
  exact PoissonDeparture.indep_precomp_preserving
    (ButterflyComponentLaws.source_law hBound left (FirstLevelDepartureStreams.samplingLaw rate p)).measurable
    (ButterflyComponentLaws.source_law hBound right (FirstLevelDepartureStreams.samplingLaw rate p)).measurable
    (ButterflyComponentLaws.sources_independent hBound left right hne (FirstLevelDepartureStreams.samplingLaw rate p))
    (LCFSTailBoundary.sources ⟨0, hd⟩ rate p) (LCFSTailBoundary.sources_preserving ⟨0, hd⟩ hr p hLoad)

/-- The smaller component's source law is attached to its actual incoming
merged point measures, rather than to replacement independent copies. -/
theorem same_arrivals (hd : 0 < d) (fixed : Component d 1 (d - 1))
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂law d rate p, ∀ v : Address (d - 1),
      BilateralRenewal.state (StationaryFirstLevel.gaps (sources hd fixed rate p pair v).1,
        (sources hd fixed rate p pair v).2) =
      ButterflyPoissonMerges.arrivals ⟨0, hd⟩ rate p pair.1 (assemble fixed v) := by
  have hf := (Measure.quasiMeasurePreserving_fst
    (μ := LCFSRoutedLayer.law (Address d) rate p)
    (ν := QueueInput.routingInputLaw (Address d) p)).ae
      (LCFSTailBoundary.same_arrivals ⟨0, hd⟩ hr p hLoad)
  filter_upwards [hf] with pair hp
  intro v
  convert hp (assemble fixed v) using 1
  rfl
end ButterflyQueues.LCFSTailComponents
