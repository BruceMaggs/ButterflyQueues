module
public import ButterflyQueues.BypassPacketHistory
public import ButterflyQueues.PacketFlowBalance
public import ButterflyQueues.NativeRateCalibration
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.BypassPacketRates
open Butterfly BypassPacketHistory StationaryPacketHistory
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

def OutputMeans (old : StationaryLayerClosure.Layer d rate p) : Prop :=
  ∀ v port (s : Set ℝ), MeasurableSet s →
    (∫⁻ sample, TwoSidedMerge.countingMeasure (old.input.output sample v port) s ∂old.measure) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume s

theorem local_births {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : StationaryButterflyStep.Sample d Ω) (v : Address d) (port : Bool) :
    (localEvents input stage sample v port).map Prod.fst =
      (StationaryButterflyStep.snapshot input stage sample v port).map Prod.fst := by
  cases port
  · exact Measure.map_map measurable_fst measurable_eraseDuration
  · rfl

theorem local_arrival_mean (old : StationaryLayerClosure.Layer d rate p) (hOld : OutputMeans old)
    (stage : Fin d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (v : Address d) (port : Bool) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ sample : (BypassStationaryLayer.next hr hp hp' hLoad old stage).Sample,
      (localEvents old.input stage sample.val v port).map Prod.fst s
        ∂(BypassStationaryLayer.next hr hp hp' hLoad old stage).measure) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume s := by
  have hFull := BypassStationaryLayer.ae_good old.input stage hr p hp hp' hLoad old.rates
  have hm : Measurable (fun sample => (StationaryButterflyStep.snapshot old.input stage sample v port).map Prod.fst s) :=
    (Measure.measurable_coe hs).comp ((Measure.measurable_map _ measurable_fst).comp
      ((measurable_pi_apply port).comp ((measurable_pi_apply v).comp (StationaryButterflyStep.measurable_snapshot old.input stage))))
  simp_rw [local_births]
  have hTransfer : (∫⁻ sample : (BypassStationaryLayer.next hr hp hp' hLoad old stage).Sample,
      (StationaryButterflyStep.snapshot old.input stage sample.val v port).map Prod.fst s
      ∂(BypassStationaryLayer.next hr hp hp' hLoad old stage).measure) =
      ∫⁻ sample, (StationaryButterflyStep.snapshot old.input stage sample v port).map Prod.fst s
        ∂StationaryButterflyStep.sampleLaw p old.measure :=
    (FullMeasureSubtype.inclusion_preserving (BypassStationaryLayer.measurableSet_good old.input stage) hFull).lintegral_comp hm
  rw [hTransfer, PacketFlowBalance.downstream_arrival_mean old.input stage p v port s hs]
  have hMeas (w : Address d) (b : Bool) : Measurable
      (fun sample => TwoSidedMerge.countingMeasure (old.input.output sample w b) s) :=
    (Measure.measurable_coe hs).comp (TwoSidedMerge.measurable_countingMeasure _ (old.input.measurable_time w b))
  simp_rw [StationaryButterflyStep.merged_countingMeasure, add_apply]
  rw [lintegral_add_left (hMeas v false), hOld v false s hs,
    hOld (flipBit stage v) true s hs, ← add_mul, NativeRateCalibration.port_rates_sum,
    ← mul_assoc, NativeRateCalibration.probability_mul_rate]

theorem time_intensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (events : Ω → Measure LittleLaw.PacketMark) (hm : Measurable events) (r : NNReal)
    (hMean : ∀ (s : Set ℝ), MeasurableSet s →
      (∫⁻ sample, (events sample).map Prod.fst s ∂μ) = (r : ENNReal) * volume s) :
    (μ.bind events).map Prod.fst = (r : ENNReal) • volume := by
  rw [Measure.map_bind hm.aemeasurable measurable_fst.aemeasurable]
  ext s hs
  have hBind := Measure.bind_apply (m := μ) hs ((Measure.measurable_map _ measurable_fst).comp hm).aemeasurable
  dsimp only [Function.comp_def] at hBind
  rw [hBind, smul_apply, smul_eq_mul]
  exact hMean s hs

def processOfMeans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (events : Ω → Measure LittleLaw.PacketMark) (hm : Measurable events)
    (hStationary : ∀ h, IdentDistrib (fun sample => (events sample).map (MarkedCampbell.translate h)) events μ μ)
    (r : NNReal) (hMean : ∀ (s : Set ℝ), MeasurableSet s →
      (∫⁻ sample, (events sample).map Prod.fst s ∂μ) = (r : ENNReal) * volume s) :
    MeasureCampbell.Process Ω μ where
  events := events
  measurable_events := hm
  stationary := hStationary
  finite_time_intensity := by
    rw [time_intensity events hm r hMean]
    exact IsFiniteMeasureOnCompacts.smul volume ENNReal.coe_ne_top

def localProcess (old : StationaryLayerClosure.Layer d rate p) (hOld : OutputMeans old)
    (stage : Fin d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (v : Address d) (port : Bool) :
    MeasureCampbell.Process (BypassStationaryLayer.next hr hp hp' hLoad old stage).Sample
      (BypassStationaryLayer.next hr hp hp' hLoad old stage).measure := by
  let events := fun sample : (BypassStationaryLayer.next hr hp hp' hLoad old stage).Sample =>
    localEvents old.input stage sample.val v port
  have hm : Measurable events := (measurable_localEvents old.input stage v port).comp measurable_subtypeVal
  apply processOfMeans events hm _ (RoutedPoissonSourceLaw.portRate rate p port)
    (local_arrival_mean old hOld stage hr hp hp' hLoad v port)
  intro h
  let shifted := (BypassStationaryLayer.next hr hp hp' hLoad old stage).input.preserving h
  refine ⟨((Measure.measurable_map _ (MarkedCampbell.measurable_translate h)).comp hm).aemeasurable, hm.aemeasurable, ?_⟩
  have he : (fun sample => (events sample).map (MarkedCampbell.translate h)) =
      events ∘ (BypassStationaryLayer.next hr hp hp' hLoad old stage).input.timeShift h := by
    funext sample
    exact (localEvents_covariance old.input stage sample.val v port h).symm
  rw [he, ← Measure.map_map hm shifted.measurable, shifted.map_eq]

theorem local_output_identity (old : StationaryLayerClosure.Layer d rate p) (stage : Fin d)
    (sample : BypassStationaryLayer.GoodSample old.input stage) (v : Address d) (port : Bool)
    (hStable : RoutedFifo.Stable (StationaryButterflyStep.merged old.input stage sample.val.1 v).time (sample.val.2 v) true) :
    TwoSidedMerge.countingMeasure (BypassStationaryLayer.regularOutput old.input stage sample v port) =
      (localEvents old.input stage sample.val v port).map MarkedCampbell.departureEpoch := by
  cases port
  · change (Measure.sum fun i => Measure.dirac ((StationaryButterflyStep.merged old.input stage sample.val.1 v).time
        (BilateralSelection.index (sample.val.2 v) false i))) = _
    trans Measure.sum (fun i => if sample.val.2 v i = false then
      Measure.dirac ((StationaryButterflyStep.merged old.input stage sample.val.1 v).time i) else 0)
    · exact BilateralSelection.sum_selected _ _ (sample.property.1 v false)
        (fun i => Measure.dirac ((StationaryButterflyStep.merged old.input stage sample.val.1 v).time i))
    change _ = ((StationaryButterflyStep.snapshot old.input stage sample.val v false).map eraseDuration).map MarkedCampbell.departureEpoch
    rw [Measure.map_map MarkedCampbell.measurable_departureEpoch measurable_eraseDuration]
    have hFun : MarkedCampbell.departureEpoch ∘ eraseDuration = (Prod.fst : LittleLaw.PacketMark → ℝ) := by
      funext packet
      simp [eraseDuration, MarkedCampbell.departureEpoch]
    rw [hFun]
    unfold StationaryButterflyStep.snapshot MarkedCampbell.countingMeasure
    rw [Measure.map_sum measurable_fst.aemeasurable]
    congr 1
    funext i
    by_cases hi : sample.val.2 v i = false <;>
      simp [StationaryButterflyStep.packets, hi, MarkedCampbell.eventMeasure, Measure.map_dirac' measurable_fst]
  · exact StationaryButterflyStep.countingMeasure_indexedOutput old.input stage sample.val v true (sample.property.1 v true) hStable

theorem next_outputMeans (old : StationaryLayerClosure.Layer d rate p) (hOld : OutputMeans old)
    (stage : Fin d) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    OutputMeans (BypassStationaryLayer.next hr hp hp' hLoad old stage) := by
  intro v port s hs
  calc
    _ = ∫⁻ sample, (localEvents old.input stage sample.val v port).map MarkedCampbell.departureEpoch s
        ∂(BypassStationaryLayer.next hr hp hp' hLoad old stage).measure := by
      apply lintegral_congr_ae
      filter_upwards [ae_stable old stage hr hp hp' hLoad] with sample hStable
      exact congrArg (fun M : Measure ℝ => M s) (local_output_identity old stage sample v port (hStable v))
    _ = ∫⁻ sample, (localEvents old.input stage sample.val v port).map Prod.fst s
        ∂(BypassStationaryLayer.next hr hp hp' hLoad old stage).measure :=
      PacketFlowBalance.expected_departures_eq_arrivals (localProcess old hOld stage hr hp hp' hLoad v port) s hs
    _ = _ := local_arrival_mean old hOld stage hr hp hp' hLoad v port s hs

theorem source_outputMeans (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    OutputMeans (BypassPoissonBoundary.layer d hr hp hp') := by
  intro v port s hs
  have hProb : ∀ index : Address d × Bool,
      IsProbabilityMeasure (PoissonClockFlow.law (RoutedPoissonSourceLaw.portRate rate p index.2)) :=
    fun index => PoissonClockFlow.law_probability (BypassPoissonBoundary.port_positive hr hp hp' index.2)
  have hEval : MeasurePreserving (fun sample : BypassPoissonBoundary.Sample d => PoissonClockFlow.points (sample (v, port)))
      (BypassPoissonBoundary.law d rate p) (EquilibriumExponential.sourceLaw (RoutedPoissonSourceLaw.portRate rate p port)) :=
    (PoissonClockFlow.points_preserving (BypassPoissonBoundary.port_positive hr hp hp' port)).comp
      (measurePreserving_eval_infinitePi _ (v, port))
  change (∫⁻ sample, PoissonClockFlow.points (sample (v, port)) s ∂BypassPoissonBoundary.law d rate p) = _
  rw [hEval.lintegral_comp (Measure.measurable_coe hs)]
  exact SourceIntensity.expected_count (BypassPoissonBoundary.port_positive hr hp hp' port) s hs

variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)

theorem native_outputMeans (n : ℕ) (hn : n < d) :
    OutputMeans (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base := by
  induction n with
  | zero => exact next_outputMeans _ (source_outputMeans hr hp hp') _ hr hp hp' hLoad
  | succ n ih => exact next_outputMeans _ (ih (by omega)) _ hr hp hp' hLoad

theorem native_arrival_mean (n : ℕ) (hn : n < d) (level : ℕ) (hLevel : level < n + 1)
    (v : Address d) (port : Bool) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ sample, ((BypassPacketHistory.native hr hp hp' hLoad n hn).events sample level (v, port)).map Prod.fst s
      ∂(BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure) =
        (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume s := by
  induction n with
  | zero =>
    have he : level = 0 := by omega
    subst level
    exact local_arrival_mean _ (source_outputMeans hr hp hp') _ hr hp hp' hLoad v port s hs
  | succ n ih =>
    let old := (BypassNativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin d := ⟨n, by omega⟩
    have hLength : old.length = n + 1 := BypassNativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)
    by_cases he : level = n + 1
    · have hEvents (sample : (BypassNativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) :
        (BypassPacketHistory.native hr hp hp' hLoad (n + 1) hn).events sample level (v, port) =
          localEvents old.base.input stage sample.val v port := by
        change (if level = old.length then _ else _) = _
        rw [ite_eq_left (he.trans hLength.symm)]
      simp_rw [hEvents]
      exact local_arrival_mean old.base (native_outputMeans hr hp hp' hLoad n (by omega)) stage hr hp hp' hLoad v port s hs
    · have hEvents (sample : (BypassNativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) :
        (BypassPacketHistory.native hr hp hp' hLoad (n + 1) hn).events sample level (v, port) =
          (BypassPacketHistory.native hr hp hp' hLoad n (by omega)).events
            (BypassJointStationaryNetwork.projection hr hp hp' hLoad old.base stage sample) level (v, port) := by
        change (if level = old.length then _ else _) = _
        rw [ite_eq_right (by omega)]
      simp_rw [hEvents]
      have hm : Measurable (fun sample => ((BypassPacketHistory.native hr hp hp' hLoad n (by omega)).events sample level (v, port)).map Prod.fst s) :=
        (Measure.measurable_coe hs).comp ((Measure.measurable_map _ measurable_fst).comp
          ((BypassPacketHistory.native hr hp hp' hLoad n (by omega)).measurable_events level (v, port)))
      have hTransfer := (BypassJointStationaryNetwork.projection_preserving hr hp hp' hLoad old.base stage).lintegral_comp hm
      exact hTransfer.trans (ih (by omega) (by omega))

def nativeProcess (n : ℕ) (hn : n < d) (level : ℕ) (hLevel : level < n + 1)
    (v : Address d) (port : Bool) :
    MeasureCampbell.Process (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.Sample
      (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure :=
  processOfMeans _ ((BypassPacketHistory.native hr hp hp' hLoad n hn).measurable_events level (v, port))
    ((BypassPacketHistory.native hr hp hp' hLoad n hn).events_stationary _ level (v, port))
    (RoutedPoissonSourceLaw.portRate rate p port)
    (native_arrival_mean hr hp hp' hLoad n hn level hLevel v port)

theorem nativeProcess_rate (n : ℕ) (hn : n < d) (level : ℕ) (hLevel : level < n + 1)
    (v : Address d) (port : Bool) :
    (nativeProcess hr hp hp' hLoad n hn level hLevel v port).rate =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) := by
  let process := nativeProcess hr hp hp' hLoad n hn level hLevel v port
  have hMean := native_arrival_mean hr hp hp' hLoad n hn level hLevel v port (Ioc (0 : ℝ) 1) measurableSet_Ioc
  rw [process.rate_eq_expected_unitCount]
  change (∫⁻ sample, ((BypassPacketHistory.native hr hp hp' hLoad n hn).events sample level (v, port))
      (Ioc (0 : ℝ) 1 ×ˢ univ) ∂(BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure) = _
  have he : (Prod.fst : LittleLaw.PacketMark → ℝ) ⁻¹' Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 ×ˢ univ := by ext packet; simp
  simpa only [Measure.map_apply measurable_fst measurableSet_Ioc, he, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hMean

end ButterflyQueues.BypassPacketRates
