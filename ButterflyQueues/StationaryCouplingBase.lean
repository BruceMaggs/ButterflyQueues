module
public import ButterflyQueues.FullMeasurePullback
public import ButterflyQueues.AdaptiveRoutingLaw
public import ButterflyQueues.RetainedInitialLayer

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.StationaryCouplingBase
open Butterfly SourceRoutingFactorization

abbrev Raw (d : ℕ) := (Address d → BilateralRenewal.Gaps × ℝ) × (Address d → ℤ → Bool)

noncomputable def rawLaw (d : ℕ) (rate : ℝ≥0) (p : unitInterval) : Measure (Raw d) :=
  (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
    (QueueInput.routingInputLaw (Address d) p)

def sources {d : ℕ} (raw : Raw d) : BilateralButterflyConstruction.Sources d :=
  fun v => packPhase (raw.1 v, raw.2 v)

theorem sources_preserving (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (@sources d) (rawLaw d rate p)
      (BilateralButterflyConstruction.sourceLaw d rate p) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hPack := pack_infinitePi
    (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)
    (fun _ : Address d => QueueInput.inputLaw (bernoulliMeasure true false p))
  have hCoordinate : MeasurePreserving
      (fun array : Address d → (BilateralRenewal.Gaps × ℝ) × (ℤ → Bool) =>
        fun v => packPhase (array v))
      (Measure.infinitePi (fun _ : Address d => (PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p))))
      (BilateralButterflyConstruction.sourceLaw d rate p) := by
    refine ⟨measurable_pi_iff.mpr (fun v => packPhaseEquiv.measurable.comp (measurable_pi_apply v)), ?_⟩
    have hMap := Measure.infinitePi_map_pi
      (μ := fun _ : Address d => (PoissonOriginCalibration.samplingLaw rate).prod
        (QueueInput.inputLaw (bernoulliMeasure true false p)))
      (fun _ : Address d => packPhaseEquiv.measurable)
    have hFunction : (⇑packPhaseEquiv) = packPhase := rfl
    rw [hFunction] at hMap
    simp_rw [(packPhase_preserving hr p).map_eq] at hMap
    exact hMap
  exact hCoordinate.comp hPack

noncomputable def toRaw {d : ℕ} (raw : Raw d) : RetainedInitialLayer.Raw d :=
  RetainedInitialLayer.encode d (BilateralButterflyConstruction.configuration (sources raw))

theorem toRaw_preserving (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (@toRaw d) (rawLaw d rate p) (RetainedInitialLayer.rawLaw d rate p) := by
  have hConfig : MeasurePreserving (@BilateralButterflyConstruction.configuration d)
      (BilateralButterflyConstruction.sourceLaw d rate p) (StationaryFirstMerge.law d rate p) :=
    ⟨BilateralButterflyConstruction.measurable_configuration d,
      BilateralButterflyConstruction.sourceLaw_map_configuration d hr p⟩
  have hEncode : MeasurePreserving (RetainedInitialLayer.encode d) (StationaryFirstMerge.law d rate p)
      (RetainedInitialLayer.rawLaw d rate p) := ⟨RetainedInitialLayer.measurable_encode d, rfl⟩
  exact hEncode.comp (hConfig.comp (sources_preserving d hr p))

def Good {d : ℕ} (raw : Raw d) : Prop := RetainedInitialLayer.Good (toRaw raw)

abbrev Sample (d : ℕ) := {raw : Raw d // Good raw}

noncomputable def law (d : ℕ) (rate : ℝ≥0) (p : unitInterval) : Measure (Sample d) :=
  FullMeasureSubtype.law (rawLaw d rate p) {raw | Good raw}

noncomputable def projection {d : ℕ} (sample : Sample d) : RetainedInitialLayer.Sample d :=
  ⟨toRaw sample.val, sample.property⟩

theorem measurableSet_good (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurableSet {raw : Raw d | Good raw} :=
  (RetainedInitialLayer.measurableSet_good d).preimage (toRaw_preserving d hr p).measurable

theorem ae_good (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ raw ∂rawLaw d rate p, Good raw :=
  (toRaw_preserving d hr p).quasiMeasurePreserving.ae
    (RetainedInitialLayer.ae_good d hr p hp hp' hLoad)

theorem projection_preserving (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (@projection d) (law d rate p) (RetainedInitialLayer.law d rate p) :=
  FullMeasurePullback.preserving toRaw (toRaw_preserving d hr p)
    {raw | RetainedInitialLayer.Good raw} (RetainedInitialLayer.measurableSet_good d)
    (RetainedInitialLayer.ae_good d hr p hp hp' hLoad)

theorem law_probability (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    IsProbabilityMeasure (law d rate p) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hRaw : IsProbabilityMeasure (rawLaw d rate p) := by unfold rawLaw; infer_instance
  exact FullMeasureSubtype.law_probability (measurableSet_good d hr p) (ae_good d hr p hp hp' hLoad)

/-- On the same source sample carrying the stationary reference, adaptive
finite-start marks have their full iid law and are independent of any
observed history determined by source gaps and phase alone. -/
theorem first_routing_joint_law (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    {E : Type*} [MeasurableSpace E]
    (history : (Address d → BilateralRenewal.Gaps × ℝ) → E) (hHistory : Measurable history)
    (offset : (Address d → BilateralRenewal.Gaps × ℝ) → Address d → ℤ)
    (hOffset : ∀ v, Measurable (fun data => offset data v)) :
    MeasurePreserving
      (fun sample : Sample d => AdaptiveRoutingLaw.observeNatural history offset sample.val)
      (law d rate p)
      (((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).map history).prod
        (AdaptiveRoutingLaw.naturalRoutingLaw (Address d) p)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact AdaptiveRoutingLaw.observeNatural_good_preserving p history hHistory offset hOffset
    {raw | Good raw} (measurableSet_good d hr p) (ae_good d hr p hp hp' hLoad)

noncomputable def arrival {d : ℕ} (data : Address d → BilateralRenewal.Gaps × ℝ)
    (v : Address d) (i : ℤ) : ℝ := BilateralRenewal.anchor (data v).1 i - (data v).2

theorem measurable_arrival (d : ℕ) (v : Address d) (i : ℤ) :
    Measurable (fun data => @arrival d data v i) :=
  ((BilateralRenewal.measurable_anchor i).comp (measurable_pi_apply v).fst).sub
    (measurable_pi_apply v).snd

noncomputable def startOffset {d : ℕ} (data : Address d → BilateralRenewal.Gaps × ℝ)
    (v : Address d) : ℤ := TailCoupling.timeCut (arrival data v) 0

theorem measurable_startOffset (d : ℕ) (v : Address d) :
    Measurable (fun data => @startOffset d data v) :=
  TailCoupling.measurable_timeCut _ (fun i => measurable_arrival d v i) 0

noncomputable def external {d : ℕ} (data : Address d → BilateralRenewal.Gaps × ℝ)
    (v : Address d) (n : ℕ) : ℝ := arrival data v (startOffset data v + (n : ℤ))

theorem measurable_external (d : ℕ) (v : Address d) (n : ℕ) :
    Measurable (fun data => @external d data v n) :=
  BilateralSelection.measurable_integer_eval _ (fun i => measurable_arrival d v i)
    _ ((measurable_startOffset d v).add_const (n : ℤ))

noncomputable def history {d : ℕ} (sample : Sample d) : Raw d :=
  (sample.val.1, StationaryRouting.shiftFamily sample.val.2 (startOffset sample.val.1))

/-- The source history used by the finite-start protocol has exactly the
independent gap/phase × iid routing law, on the same probability space as the
stationary first-level reference. Its positive routing index is local to time zero. -/
theorem history_preserving (d : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    MeasurePreserving (@history d) (law d rate p) (rawLaw d rate p) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hShift := StationaryRouting.skew_preserving p id
    (MeasurePreserving.id (Measure.infinitePi
      (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)))
    (@startOffset d) (measurable_startOffset d)
  exact hShift.comp (FullMeasureSubtype.inclusion_preserving (measurableSet_good d hr p)
    (ae_good d hr p hp hp' hLoad))

end ButterflyQueues.StationaryCouplingBase
