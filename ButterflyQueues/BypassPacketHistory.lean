module
public import ButterflyQueues.StationaryPacketHistory
public import ButterflyQueues.BypassNativeFifoHistory
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.BypassPacketHistory
open Butterfly StationaryPacketHistory JointStationaryNetwork
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

def eraseDuration (packet : LittleLaw.PacketMark) : LittleLaw.PacketMark := (packet.1, 0)
theorem measurable_eraseDuration : Measurable eraseDuration := measurable_fst.prodMk measurable_const

theorem eraseDuration_translate (h : ℝ) (packet : LittleLaw.PacketMark) :
    eraseDuration (MarkedCampbell.translate h packet) = MarkedCampbell.translate h (eraseDuration packet) := rfl

theorem population_eraseDuration (events : Measure LittleLaw.PacketMark) (t : ℝ) :
    population (events.map eraseDuration) t = 0 := by
  rw [population, lintegral_map (StationaryPacketHistory.measurable_presence t) measurable_eraseDuration]
  have he : (fun packet => LittleLaw.presentAt t (eraseDuration packet)) = fun _ => (0 : ENNReal) := by
    funext packet
    simp [LittleLaw.presentAt, eraseDuration]
  rw [he, lintegral_zero]

def localEvents {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : StationaryButterflyStep.Sample d Ω) (v : Address d) (port : Bool) : Measure LittleLaw.PacketMark :=
  if port then StationaryButterflyStep.snapshot input stage sample v true
  else (StationaryButterflyStep.snapshot input stage sample v false).map eraseDuration

theorem measurable_localEvents {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d) (v : Address d) (port : Bool) :
    Measurable (fun sample => localEvents input stage sample v port) := by
  have hm (port : Bool) := (measurable_pi_apply port).comp
    ((measurable_pi_apply v).comp (StationaryButterflyStep.measurable_snapshot input stage))
  cases port
  · exact (Measure.measurable_map _ measurable_eraseDuration).comp (hm false)
  · exact hm true

theorem localEvents_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : StationaryButterflyStep.Sample d Ω) (v : Address d) (port : Bool) (h : ℝ) :
    localEvents input stage (StationaryButterflyStep.timeShift input stage h sample) v port =
      (localEvents input stage sample v port).map (MarkedCampbell.translate h) := by
  cases port
  · change ((StationaryButterflyStep.snapshot input stage
      (StationaryButterflyStep.timeShift input stage h sample) v false).map eraseDuration) = _
    rw [congrFun (congrFun (StationaryButterflyStep.snapshot_covariance input stage sample h) v) false]
    change ((StationaryButterflyStep.snapshot input stage sample v false).map
      (MarkedCampbell.translate h)).map eraseDuration =
      ((StationaryButterflyStep.snapshot input stage sample v false).map eraseDuration).map (MarkedCampbell.translate h)
    rw [Measure.map_map measurable_eraseDuration (MarkedCampbell.measurable_translate h),
      Measure.map_map (MarkedCampbell.measurable_translate h) measurable_eraseDuration]
    rfl
  · exact congrFun (congrFun (StationaryButterflyStep.snapshot_covariance input stage sample h) v) true

def source (boundary : StationaryLayerClosure.Layer d rate p) :
    Marking (BypassJointStationaryNetwork.source boundary) where
  events _ _ _ := 0
  measurable_events _ _ := measurable_const
  covariance _ _ _ _ := (Measure.map_zero _).symm
  accounting _ := Eventually.of_forall (fun _ level hLevel => by cases hLevel)

theorem ae_stable (old : StationaryLayerClosure.Layer d rate p) (stage : Fin d)
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    ∀ᵐ sample ∂(BypassStationaryLayer.next hr hp hp' hLoad old stage).measure, ∀ v,
      RoutedFifo.Stable (StationaryButterflyStep.merged old.input stage sample.val.1 v).time
        (sample.val.2 v) true := by
  have hFull := BypassStationaryLayer.ae_good old.input stage hr p hp hp' hLoad old.rates
  have hInc := FullMeasureSubtype.inclusion_preserving
    (BypassStationaryLayer.measurableSet_good old.input stage) hFull
  have hUp := hInc.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst
    (μ := old.measure) (ν := QueueInput.routingInputLaw (Address d) p)).ae old.rates)
  have hMarks := hInc.quasiMeasurePreserving.ae ((measurePreserving_snd
    (μ := old.measure) (ν := QueueInput.routingInputLaw (Address d) p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address d) p))
  filter_upwards [hUp, hMarks] with sample hs hm
  intro v
  exact RoutedFifo.stable_of_average _ _ _ _ _ (BypassRatedButterfly.diagonal_load hr hLoad)
    (StationaryButterflyStep.merged_average old.input stage hr p hp hp' sample.val.1 hs v) ((hm v).1 true)

def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : StatefulLayer d rate p) (records : Marking old) (stage : Fin d) :
    Marking (BypassJointStationaryNetwork.next hr hp hp' hLoad old stage) where
  events sample level q := if level = old.length then localEvents old.base.input stage sample.val q.1 q.2
    else records.events (BypassJointStationaryNetwork.projection hr hp hp' hLoad old.base stage sample) level q
  measurable_events level q := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact (measurable_localEvents old.base.input stage q.1 q.2).comp measurable_subtypeVal
    · simp only [ite_eq_right he]
      exact (records.measurable_events level q).comp
        (BypassJointStationaryNetwork.projection_preserving hr hp hp' hLoad old.base stage).measurable
  covariance h sample level q := by
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      exact localEvents_covariance old.base.input stage sample.val q.1 q.2 h
    · simp only [ite_eq_right he]
      exact records.covariance h _ level q
  accounting t := by
    have hOld := (BypassJointStationaryNetwork.projection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae (records.accounting t)
    filter_upwards [hOld, ae_stable old.base stage hr hp hp' hLoad] with sample hs hStable
    intro level hLevel q
    by_cases he : level = old.length
    · simp only [ite_eq_left he]
      change population _ t = FifoPopulationAccounting.countOfWork
        (if level = old.length then BypassStationaryLayer.queueWorkload old.base.input stage sample t q else _)
      rw [ite_eq_left he]
      rcases q with ⟨v, port⟩
      cases port
      · change population ((StationaryButterflyStep.snapshot old.base.input stage sample.val v false).map eraseDuration) t = _
        rw [population_eraseDuration, BypassStationaryLayer.straight_workload_zero]
        simp [FifoPopulationAccounting.countOfWork]
      · exact RoutedFifoPacketAccounting.population_eq_workload _ _ true (hStable v)
          (sample.property.1 v true) t
    · simp only [ite_eq_right he]
      change population _ t = FifoPopulationAccounting.countOfWork
        (if level = old.length then _ else old.state t _ level q)
      rw [ite_eq_right he]
      exact hs level (by change level < old.length + 1 at hLevel; omega) q

def native (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1) :
    (n : ℕ) → (hn : n < d) → Marking (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference
  | 0, _ => next hr hp hp' hLoad _ (source (BypassPoissonBoundary.layer d hr hp hp'))
      (BypassPoissonBoundary.incomingStage ⟨0, by omega⟩)
  | n + 1, hn => next hr hp hp' hLoad _ (native hr hp hp' hLoad n (by omega)) ⟨n, by omega⟩

end ButterflyQueues.BypassPacketHistory
