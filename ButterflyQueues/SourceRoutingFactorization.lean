module
public import ButterflyQueues.FirstLevelDepartureStreams
public import ButterflyQueues.StationaryRouting
public import Mathlib.MeasureTheory.Constructions.Pi

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology NNReal ENNReal

namespace ButterflyQueues.SourceRoutingFactorization

theorem pack_infinitePi {ι G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    (μ : ι → Measure G) (ν : ι → Measure M)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun pair : (ι → G) × (ι → M) => fun i => (pair.1 i, pair.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi (fun i => (μ i).prod (ν i))) := by
  have hMeas : Measurable (fun pair : (ι → G) × (ι → M) => fun i => (pair.1 i, pair.2 i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hMeas, ?_⟩
  apply ((Measure.isProjectiveLimit_infinitePi (fun i => (μ i).prod (ν i))).unique ?_).symm
  intro s
  have hG : MeasurePreserving s.restrict (Measure.infinitePi μ) (Measure.pi (fun i : s => μ i)) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict μ⟩
  have hM : MeasurePreserving s.restrict (Measure.infinitePi ν) (Measure.pi (fun i : s => ν i)) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict ν⟩
  have hSplit := measurePreserving_arrowProdEquivProdArrow G M s (fun i : s => μ i) (fun i : s => ν i)
  have hPack := MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow G M s) hSplit
  have hComp := hPack.comp (hG.prod hM)
  rw [Measure.map_map (by fun_prop) hMeas]
  exact hComp.map_eq

def pack (gaps : ℤ → ℝ≥0) (marks : ℤ → Bool) : StationaryFirstLevel.Sample :=
  fun i => (gaps i, marks i)

theorem pack_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (fun pair : (ℤ → ℝ≥0) × (ℤ → Bool) => pack pair.1 pair.2)
      ((QueueInput.inputLaw (EquilibriumExponential.gapMeasure rate)).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p)))
      (StationaryFirstLevel.baseLaw rate p) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  exact pack_infinitePi _ _

def packPhase (pair : (BilateralRenewal.Gaps × ℝ) × (ℤ → Bool)) : StationaryFirstLevel.Sample × ℝ :=
  (pack pair.1.1 pair.2, pair.1.2)

theorem packPhase_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving packPhase
      ((PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p)))
      (FirstLevelDepartureStreams.samplingLaw rate p) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have hGap := EquilibriumExponential.gapProcess_probability hr
  let gLaw := EquilibriumExponential.gapProcessLaw rate
  let mLaw := QueueInput.inputLaw (bernoulliMeasure true false p)
  have hAssoc1 := measurePreserving_prodAssoc gLaw (volume : Measure ℝ) mLaw
  have hSwap := (MeasurePreserving.id gLaw).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := mLaw))
  have hAssoc2 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc gLaw mLaw (volume : Measure ℝ))
  have hReorder := hAssoc2.comp (hSwap.comp hAssoc1)
  have hPacked := ((pack_preserving hr p).prod (MeasurePreserving.id (volume : Measure ℝ))).comp hReorder
  have hMap : MeasurePreserving packPhase
      ((gLaw.prod (volume : Measure ℝ)).prod mLaw)
      ((StationaryFirstLevel.baseLaw rate p).prod volume) := hPacked
  have hSet : packPhase ⁻¹' CycleStationarity.strip (fun _ => 0) StationaryFirstLevel.roof =
      CycleStationarity.strip (fun _ => 0) BilateralRenewal.roof ×ˢ Set.univ := by
    ext pair
    simp only [Set.mem_preimage, CycleStationarity.strip, packPhase, StationaryFirstLevel.roof,
      BilateralRenewal.roof, pack, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
  have hRestricted := hMap.restrict_preimage
    (CycleStationarity.measurableSet_strip (lower := fun _ => 0) measurable_const StationaryFirstLevel.measurable_roof)
  rw [hSet, ← Measure.restrict_prod_eq_prod_univ] at hRestricted
  refine ⟨hMap.measurable, ?_⟩
  rw [PoissonOriginCalibration.samplingLaw, FirstLevelDepartureStreams.samplingLaw,
    Measure.prod_smul_left, Measure.map_smul _ hMap.measurable.aemeasurable, hRestricted.map_eq]

def splitPhase (pair : StationaryFirstLevel.Sample × ℝ) :
    (BilateralRenewal.Gaps × ℝ) × (ℤ → Bool) :=
  ((StationaryFirstLevel.gaps pair.1, pair.2), FirstLevelDepartureStreams.marks pair.1)

def packPhaseEquiv : ((BilateralRenewal.Gaps × ℝ) × (ℤ → Bool)) ≃ᵐ
    (StationaryFirstLevel.Sample × ℝ) where
  toFun := packPhase
  invFun := splitPhase
  left_inv pair := by rcases pair with ⟨⟨g, t⟩, m⟩; rfl
  right_inv pair := by rcases pair with ⟨sample, t⟩; rfl
  measurable_toFun := by
    refine (measurable_pi_iff.mpr (fun i => ?_)).prodMk measurable_fst.snd
    exact ((measurable_pi_apply i).comp measurable_fst.fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    ((StationaryFirstLevel.measurable_gaps.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp measurable_fst).snd))

theorem splitPhase_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving splitPhase (FirstLevelDepartureStreams.samplingLaw rate p)
      ((PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p))) :=
  MeasurePreserving.symm packPhaseEquiv (packPhase_preserving hr p)

theorem split_infinitePi {ι G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    (μ : ι → Measure G) (ν : ι → Measure M)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun array : ι → G × M => ((fun i => (array i).1), fun i => (array i).2))
      (Measure.infinitePi (fun i => (μ i).prod (ν i)))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) :=
  MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow G M ι).symm
    (pack_infinitePi μ ν)

/-- The entire first-level family has independent gap/phase and routing
arrays, despite the equilibrium phase bias in each source's sampling law. -/
theorem family_split_preserving (ι : Type*) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving
      (fun sources : ι → StationaryFirstLevel.Sample × ℝ =>
        ((fun i => (splitPhase (sources i)).1), fun i => (splitPhase (sources i)).2))
      (Measure.infinitePi (fun _ : ι => FirstLevelDepartureStreams.samplingLaw rate p))
      ((Measure.infinitePi (fun _ : ι => PoissonOriginCalibration.samplingLaw rate)).prod
        (QueueInput.routingInputLaw ι p)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hCoordinate : MeasurePreserving
      (fun sources : ι → StationaryFirstLevel.Sample × ℝ => fun i => splitPhase (sources i))
      (Measure.infinitePi (fun _ : ι => FirstLevelDepartureStreams.samplingLaw rate p))
      (Measure.infinitePi (fun _ : ι => (PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p)))) := by
    refine ⟨measurable_pi_iff.mpr (fun i => packPhaseEquiv.symm.measurable.comp (measurable_pi_apply i)), ?_⟩
    have hMap := Measure.infinitePi_map_pi
      (μ := fun _ : ι => FirstLevelDepartureStreams.samplingLaw rate p)
      (fun _ : ι => packPhaseEquiv.symm.measurable)
    have hFunction : (⇑packPhaseEquiv.symm) = splitPhase := rfl
    rw [hFunction] at hMap
    simp_rw [(splitPhase_preserving hr p).map_eq] at hMap
    exact hMap
  exact (split_infinitePi _ _).comp hCoordinate

end ButterflyQueues.SourceRoutingFactorization
