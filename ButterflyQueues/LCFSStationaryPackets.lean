module
public import ButterflyQueues.Campbell
public import ButterflyQueues.LCFSArrivalMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSStationaryPackets
open BilateralRenewal LCFSSourcePaths MarkedCampbell
abbrev Sample := Gaps × ℝ

def markify (event : LCFSCycles.Event) : Mark := (event.1, Real.toNNReal (event.2 - event.1))

theorem measurable_markify : Measurable markify :=
  measurable_fst.prodMk (measurable_real_toNNReal.comp (measurable_snd.sub measurable_fst))

def packets (pair : Sample) (i : ℤ) : Unit ⊕ Mark :=
  Sum.inr (markify (anchor pair.1 i - pair.2, departure (anchor pair.1) i - pair.2))

theorem measurable_packet (i : ℤ) : Measurable (fun pair : Sample => packets pair i) := by
  have ha := ((measurable_anchor i).comp measurable_fst).sub measurable_snd
  have hd := ((measurable_departure i).comp
    (measurable_pi_iff.mpr (fun j => (measurable_anchor j).comp measurable_fst))).sub measurable_snd
  exact measurable_inr.comp (measurable_markify.comp (ha.prodMk hd))

theorem counting_eq (pair : Sample) : countingMeasure (packets pair) = (records pair).map markify := by
  rw [countingMeasure, records, Measure.map_sum measurable_markify.aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [Measure.map_dirac' measurable_markify]
  rfl

theorem measurable_counts : Measurable (fun pair : Sample => countingMeasure (packets pair)) :=
  measurable_countingMeasure packets measurable_packet

theorem transform_move (h : ℝ) (path : Measure LCFSCycles.Event) :
    (LCFSCycles.moveOrigin (-h) path).map markify = (path.map markify).map (translate h) := by
  unfold LCFSCycles.moveOrigin
  rw [Measure.map_map measurable_markify (LCFSCycles.measurable_moveEvent (-h)),
    Measure.map_map (measurable_translate h) measurable_markify]
  congr 1
  funext event
  apply Prod.ext
  · dsimp [markify, LCFSCycles.moveEvent, translate]
    ring
  · change Real.toNNReal ((event.2 - -h) - (event.1 - -h)) = Real.toNNReal (event.2 - event.1)
    congr 1
    ring

theorem stationary {rate : ℝ≥0} (hr : 0 < rate) (h : ℝ) :
    IdentDistrib (fun pair : Sample => (countingMeasure (packets pair)).map (translate h))
      (fun pair => countingMeasure (packets pair))
      (PoissonOriginCalibration.samplingLaw rate) (PoissonOriginCalibration.samplingLaw rate) := by
  let H : Measure LCFSCycles.Event → Measure Mark := fun path => path.map markify
  have hmH : Measurable H := Measure.measurable_map _ measurable_markify
  have hp : MeasurePreserving records (PoissonOriginCalibration.samplingLaw rate) (law rate) :=
    ⟨measurable_records, samplingLaw_map_records rate⟩
  have hH : MeasurePreserving H (law rate) ((law rate).map H) := ⟨hmH, rfl⟩
  have hl := hH.comp ((law_stationary hr (-h)).comp hp)
  have ht := hH.comp hp
  have hLeft : (fun pair : Sample => (countingMeasure (packets pair)).map (translate h)) =
      H ∘ LCFSCycles.moveOrigin (-h) ∘ records := by
    funext pair
    rw [counting_eq, ← transform_move]
    rfl
  have hRight : (fun pair : Sample => countingMeasure (packets pair)) = H ∘ records := funext counting_eq
  rw [hLeft, hRight]
  exact ⟨hl.measurable.aemeasurable, ht.measurable.aemeasurable, hl.map_eq.trans ht.map_eq.symm⟩

theorem time_projection (pair : Sample) :
    (countingMeasure (packets pair)).map Prod.fst = LCFSCycles.arrivalProcess (records pair) := by
  rw [counting_eq, Measure.map_map measurable_fst measurable_markify]
  rfl

theorem time_intensity {rate : ℝ≥0} (hr : 0 < rate) :
    ((PoissonOriginCalibration.samplingLaw rate).bind (fun pair => countingMeasure (packets pair))).map Prod.fst =
      SourceIntensity.intensity rate := by
  have hp : MeasurePreserving (LCFSCycles.arrivalProcess ∘ records)
      (PoissonOriginCalibration.samplingLaw rate) (EquilibriumExponential.sourceLaw rate) := by
    refine ⟨LCFSCycles.measurable_arrivalProcess.comp measurable_records, ?_⟩
    rw [← Measure.map_map LCFSCycles.measurable_arrivalProcess measurable_records,
      samplingLaw_map_records, law_arrival_marginal hr]
  rw [Measure.map_bind measurable_counts.aemeasurable measurable_fst.aemeasurable]
  simp_rw [time_projection]
  have hb := Measure.bind_map (m := PoissonOriginCalibration.samplingLaw rate)
    (f := LCFSCycles.arrivalProcess ∘ records) (g := id) hp.measurable.aemeasurable measurable_id.aemeasurable
  rw [hp.map_eq] at hb
  exact hb.symm

/-- The actual stationary LCFS lifetime records satisfy Campbell's
hypotheses with no assumed packet-law or finite-intensity identification. -/
def process (rate : ℝ≥0) (hr : 0 < rate) : StationaryPackets Sample (PoissonOriginCalibration.samplingLaw rate) where
  packets := packets
  measurable_packet := measurable_packet
  stationary := stationary hr
  finite_time_intensity := by
    rw [time_intensity hr, SourceIntensity.intensity_eq hr]
    exact IsFiniteMeasureOnCompacts.smul volume ENNReal.coe_ne_top

/-- The Campbell rate computed from the actual marked records is the
specified external Poisson rate. -/
theorem rate_eq (rate : ℝ≥0) (hr : 0 < rate) : (process rate hr).rate = (rate : ℝ≥0∞) := by
  change unitMarks ((PoissonOriginCalibration.samplingLaw rate).bind (fun pair => countingMeasure (packets pair))) Set.univ = _
  rw [unitMarks_apply _ _ MeasurableSet.univ]
  calc
    _ = (((PoissonOriginCalibration.samplingLaw rate).bind (fun pair => countingMeasure (packets pair))).map Prod.fst)
        (Ioc (0 : ℝ) 1) := by
      rw [Measure.map_apply measurable_fst measurableSet_Ioc]
      congr 1
      ext event
      simp
    _ = (rate : ℝ≥0∞) := by
      rw [time_intensity hr, SourceIntensity.intensity_eq hr, Measure.smul_apply]
      simp

/-- Little's law for the original stationary LCFS packet lifetimes,
with Campbell's hypotheses and its exact rate supplied by proved facts. -/
theorem marked_little_law (rate : ℝ≥0) (hr : 0 < rate) :
    (∫⁻ pair, LittleLaw.packetSum LittleLaw.presentAtZero (packets pair) ∂PoissonOriginCalibration.samplingLaw rate) =
      (rate : ℝ≥0∞) * (process rate hr).meanDelay := by
  have h := (process rate hr).little_law
  rw [rate_eq] at h
  exact h
end ButterflyQueues.LCFSStationaryPackets
