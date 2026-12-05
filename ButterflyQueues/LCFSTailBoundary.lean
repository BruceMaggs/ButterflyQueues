module
public import ButterflyQueues.ButterflyPoissonMerges
public import ButterflyQueues.SourceRoutingFactorization
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.LCFSTailBoundary
open BilateralRenewal
variable {A : Type*} [Fintype A]

def decodeFamily (streams : A → Measure ℝ) (v : A) : Gaps × ℝ := PoissonSourceDecoder.decode (streams v)

theorem measurable_decodeFamily : Measurable (decodeFamily (A := A)) :=
  measurable_pi_iff.mpr (fun v => PoissonSourceDecoder.measurable_decode.comp (measurable_pi_apply v))

theorem decodeFamily_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving (decodeFamily (A := A))
      (Measure.infinitePi (fun _ : A => EquilibriumExponential.sourceLaw rate))
      (Measure.infinitePi (fun _ : A => PoissonOriginCalibration.samplingLaw rate)) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  refine ⟨measurable_decodeFamily, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : A => EquilibriumExponential.sourceLaw rate)
    (fun _ : A => PoissonSourceDecoder.measurable_decode)
  simp_rw [(PoissonSourceDecoder.decode_preserving hr).map_eq] at h
  exact h

def packFamily (pair : (A → Gaps × ℝ) × (A → ℤ → Bool)) (v : A) : LCFSRoutedSwitch.Sample :=
  SourceRoutingFactorization.packPhase (pair.1 v, pair.2 v)

theorem measurable_packFamily : Measurable (packFamily (A := A)) :=
  measurable_pi_iff.mpr (fun v =>
    (show Measurable SourceRoutingFactorization.packPhase from SourceRoutingFactorization.packPhaseEquiv.measurable).comp
      (((measurable_pi_apply v).comp measurable_fst).prodMk ((measurable_pi_apply v).comp measurable_snd)))

theorem packFamily_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (packFamily (A := A))
      ((Measure.infinitePi (fun _ : A => PoissonOriginCalibration.samplingLaw rate)).prod
        (QueueInput.routingInputLaw A p)) (LCFSRoutedLayer.law A rate p) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hZip := SourceRoutingFactorization.pack_infinitePi
    (fun _ : A => PoissonOriginCalibration.samplingLaw rate)
    (fun _ : A => QueueInput.inputLaw (bernoulliMeasure true false p))
  have hCoordinate : MeasurePreserving
      (fun array : A → (Gaps × ℝ) × (ℤ → Bool) => fun v => SourceRoutingFactorization.packPhase (array v))
      (Measure.infinitePi (fun _ : A => (PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p)))) (LCFSRoutedLayer.law A rate p) := by
    refine ⟨measurable_pi_iff.mpr (fun v =>
      (show Measurable SourceRoutingFactorization.packPhase from SourceRoutingFactorization.packPhaseEquiv.measurable).comp
        (measurable_pi_apply v)), ?_⟩
    have h := Measure.infinitePi_map_pi
      (μ := fun _ : A => (PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p)))
      (fun _ : A => (show Measurable SourceRoutingFactorization.packPhase from
        SourceRoutingFactorization.packPhaseEquiv.measurable))
    simp_rw [(SourceRoutingFactorization.packPhase_preserving hr p).map_eq] at h
    exact h
  exact hCoordinate.comp hZip

open Butterfly
variable {d : ℕ}

def gaps (stage : Fin d) (rate : ℝ≥0) (p : unitInterval) (sources : LCFSRoutedLayer.Sample (Address d)) :
    Address d → Gaps × ℝ := decodeFamily (ButterflyPoissonMerges.arrivals stage rate p sources)

theorem gaps_preserving (stage : Fin d) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (gaps stage rate p) (LCFSRoutedLayer.law (Address d) rate p)
      (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)) :=
  (decodeFamily_preserving hr).comp
    ⟨ButterflyPoissonMerges.measurable_arrivals stage rate p,
      ButterflyPoissonMerges.arrivals_joint_law stage hr p hLoad⟩

/-- Canonical indexing recovers the actual merged arrival measure at
every downstream switch; it does not resample a new Poisson source. -/
theorem same_arrivals (stage : Fin d) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ sources ∂LCFSRoutedLayer.law (Address d) rate p, ∀ v,
      BilateralRenewal.state (gaps stage rate p sources v) =
        ButterflyPoissonMerges.arrivals stage rate p sources v := by
  have := EquilibriumExponential.sourceLaw_probability rate
  apply ae_all_iff.mpr
  intro v
  have hMarg := (measurePreserving_eval_infinitePi
    (fun _ : Address d => EquilibriumExponential.sourceLaw rate) v).comp
      (show MeasurePreserving (ButterflyPoissonMerges.arrivals stage rate p)
        (LCFSRoutedLayer.law (Address d) rate p)
        (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) from
        ⟨ButterflyPoissonMerges.measurable_arrivals stage rate p,
          ButterflyPoissonMerges.arrivals_joint_law stage hr p hLoad⟩)
  exact hMarg.quasiMeasurePreserving.ae (PoissonSourceDecoder.state_decode_ae hr)

def sources (stage : Fin d) (rate : ℝ≥0) (p : unitInterval)
    (pair : LCFSRoutedLayer.Sample (Address d) × (Address d → ℤ → Bool)) : LCFSRoutedLayer.Sample (Address d) :=
  packFamily (gaps stage rate p pair.1, pair.2)

/-- Appending fresh unchanged iid routing marks to the actual merged
LCFS departures restores the original joint marked-source law for the
FIFO tail, including deterministic routing at p=0 or p=1. -/
theorem sources_preserving (stage : Fin d) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (sources stage rate p)
      ((LCFSRoutedLayer.law (Address d) rate p).prod (QueueInput.routingInputLaw (Address d) p))
      (LCFSRoutedLayer.law (Address d) rate p) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address d) rate p) := by
    unfold LCFSRoutedLayer.law; infer_instance
  exact (packFamily_preserving hr p).comp
    ((gaps_preserving stage hr p hLoad).prod (MeasurePreserving.id (QueueInput.routingInputLaw (Address d) p)))
end ButterflyQueues.LCFSTailBoundary
