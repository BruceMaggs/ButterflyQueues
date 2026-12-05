module
public import ButterflyQueues.RoutedHopAccounting
public import ButterflyQueues.NativeCumulativeDelay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.RoutedDepartureFlow
open Butterfly TwoSidedMerge PacketJourneyStep PacketJourneyTransport RoutedHopAccounting
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

def tagDeparture (tag : Bool × LittleLaw.PacketMark) : Bool × ℝ :=
  (tag.1, MarkedCampbell.departureEpoch tag.2)

theorem measurable_tagDeparture : Measurable tagDeparture :=
  measurable_fst.prodMk (MarkedCampbell.measurable_departureEpoch.comp measurable_snd)

theorem forwardedRecord_departure (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    MarkedCampbell.departureEpoch (forwardedRecord input stage pair v port i).2 =
      nextDeparture input stage pair v port i := by
  change (forwardedRecord input stage pair v port i).2.1 +
    ((forwardedRecord input stage pair v port i).2.2 : ℝ) = _
  rw [forwardedRecord_arrival, forwardedRecord_duration,
    Real.coe_toNNReal _ (by linarith [nextDeparture_release input stage pair v port i])]
  ring

theorem forwarded_tag_departure (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    tagDeparture (forwardedRecord input stage pair v port i) =
      (outgoingPort input stage pair v port i, nextDeparture input stage pair v port i) := by
  apply Prod.ext
  · rfl
  · exact forwardedRecord_departure input stage pair v port i

theorem forwarded_label_departures (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) :
    Measure.sum (fun label : Bool × ℤ => Measure.dirac
      (outgoingPort input stage pair (destination stage v label.1) label.1 label.2,
        nextDeparture input stage pair (destination stage v label.1) label.1 label.2)) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => (port, MarkedCampbell.departureEpoch packet))) := by
  have hMap := congrArg (fun M : Measure (Bool × LittleLaw.PacketMark) => M.map tagDeparture)
    (forwarded_label_measure input stage pair v)
  rw [Measure.map_sum measurable_tagDeparture.aemeasurable,
    Measure.map_sum measurable_tagDeparture.aemeasurable] at hMap
  have hLeft (label : Bool × ℤ) :
      (Measure.dirac (forwardedRecord input stage pair (destination stage v label.1) label.1 label.2)).map tagDeparture =
      Measure.dirac (outgoingPort input stage pair (destination stage v label.1) label.1 label.2,
        nextDeparture input stage pair (destination stage v label.1) label.1 label.2) := by
    rw [Measure.map_dirac' measurable_tagDeparture, forwarded_tag_departure]
  have hRight (port : Bool) :
      ((StationaryButterflyStep.snapshot input stage pair.val v port).map (fun packet => (port, packet))).map tagDeparture =
      (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => (port, MarkedCampbell.departureEpoch packet)) := by
    rw [Measure.map_map measurable_tagDeparture (show Measurable (fun packet : LittleLaw.PacketMark => (port, packet)) from
      measurable_const.prodMk measurable_id)]
    rfl
  simp_rw [hLeft, hRight] at hMap
  exact hMap

/-- One switch conserves the complete tagged departure-time measure
under its actual merged arrivals and local routing choices. -/
theorem forwarded_time_departures (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d)
    (hStrict : ∀ port, StrictMono (input.output pair.val.1 (destination stage v port) port).time) :
    Measure.sum (fun port : Bool => (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
      (fun t => ((advance input stage pair ((destination stage v port, port), t)).1.2,
        (advance input stage pair ((destination stage v port, port), t)).2))) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => (port, MarkedCampbell.departureEpoch packet))) := by
  have hEach (port : Bool) := countingMeasure_packetIndex_map
    (input.output pair.val.1 (destination stage v port) port) (hStrict port)
    (fun i => (outgoingPort input stage pair (destination stage v port) port i,
      nextDeparture input stage pair (destination stage v port) port i))
  change Measure.sum (fun port : Bool => (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
    (fun t => (outgoingPort input stage pair (destination stage v port) port
      (PacketJourneyCovariance.packetIndex (input.output pair.val.1 (destination stage v port) port) t),
      nextDeparture input stage pair (destination stage v port) port
      (PacketJourneyCovariance.packetIndex (input.output pair.val.1 (destination stage v port) port) t)))) = _
  simp_rw [hEach]
  rw [Measure.sum_sum]
  exact forwarded_label_departures input stage pair v
def tagAddress (v : Address d) (tag : Bool × ℝ) : Position d := ((v, tag.1), tag.2)

theorem measurable_tagAddress (v : Address d) : Measurable (tagAddress v) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

theorem per_switch_positions (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d)
    (hStrict : ∀ port, StrictMono (input.output pair.val.1 (destination stage v port) port).time) :
    Measure.sum (fun port : Bool => (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
      (fun t => advance input stage pair ((destination stage v port, port), t))) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => ((v, port), MarkedCampbell.departureEpoch packet))) := by
  have hMap := congrArg (fun M : Measure (Bool × ℝ) => M.map (tagAddress v))
    (forwarded_time_departures input stage pair v hStrict)
  rw [Measure.map_sum (measurable_tagAddress v).aemeasurable,
    Measure.map_sum (measurable_tagAddress v).aemeasurable] at hMap
  have hLeft (port : Bool) :
      ((countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
        (fun t => ((advance input stage pair ((destination stage v port, port), t)).1.2,
          (advance input stage pair ((destination stage v port, port), t)).2))).map (tagAddress v) =
      (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
        (fun t => advance input stage pair ((destination stage v port, port), t)) := by
    have hPack : Measurable (fun t : ℝ => (pair, (((destination stage v port, port), t) : Position d))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hAdvance := (measurable_advance input stage).comp hPack
    have hProject : Measurable (fun t : ℝ =>
        ((advance input stage pair ((destination stage v port, port), t)).1.2,
          (advance input stage pair ((destination stage v port, port), t)).2)) := by
      have hAdv : Measurable (fun t : ℝ => advance input stage pair ((destination stage v port, port), t)) := by
        simpa only [Function.comp_def] using hAdvance
      exact (measurable_snd.comp (measurable_fst.comp hAdv)).prodMk (measurable_snd.comp hAdv)
    rw [Measure.map_map (measurable_tagAddress v) hProject]
    apply congrArg (fun g => (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map g)
    funext t
    apply Prod.ext
    · apply Prod.ext
      · exact (destination_destination stage v port).symm
      · rfl
    · rfl
  have hRight (port : Bool) :
      ((StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => (port, MarkedCampbell.departureEpoch packet))).map (tagAddress v) =
      (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => ((v, port), MarkedCampbell.departureEpoch packet)) := by
    rw [Measure.map_map (measurable_tagAddress v) (show Measurable
      (fun packet : LittleLaw.PacketMark => (port, MarkedCampbell.departureEpoch packet)) from
      measurable_const.prodMk MarkedCampbell.measurable_departureEpoch)]
    rfl
  simp_rw [hLeft, hRight] at hMap
  exact hMap

def routeEquiv (stage : Fin d) : (Address d × Bool) ≃ (Address d × Bool) where
  toFun q := (destination stage q.1 q.2, q.2)
  invFun q := (destination stage q.1 q.2, q.2)
  left_inv q := Prod.ext (destination_destination stage q.1 q.2) rfl
  right_inv q := Prod.ext (destination_destination stage q.1 q.2) rfl

def positions (input : StationaryButterflyStep.Input d Ω μ) (sample : Ω) : Measure (Position d) :=
  Measure.sum (fun q : Address d × Bool => (countingMeasure (input.output sample q.1 q.2)).map
    (fun t => (q, t)))

def departureRecords (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) : Measure (Position d) :=
  Measure.sum (fun q : Address d × Bool => (StationaryButterflyStep.snapshot input stage pair.val q.1 q.2).map
    (fun packet => (q, MarkedCampbell.departureEpoch packet)))

/-- Complete one-level physical conservation of packet output locations
and departure epochs, preserving the actual butterfly wiring and routing. -/
theorem positions_advance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage)
    (hStrict : ∀ v port, StrictMono (input.output pair.val.1 v port).time) :
    (positions input pair.val.1).map (advance input stage pair) = departureRecords input stage pair := by
  have hAdvance : Measurable (advance input stage pair) :=
    (measurable_advance input stage).comp measurable_prodMk_left
  let f : (Address d × Bool) → Measure (Position d) := fun q =>
    (countingMeasure (input.output pair.val.1 q.1 q.2)).map (fun t => advance input stage pair (q, t))
  have hEach (q : Address d × Bool) :
      ((countingMeasure (input.output pair.val.1 q.1 q.2)).map (fun t => (q, t))).map (advance input stage pair) = f q := by
    rw [Measure.map_map hAdvance (show Measurable (fun t : ℝ => (q, t)) from measurable_const.prodMk measurable_id)]
    rfl
  have hReindex := Measure.sum_comp_equiv (routeEquiv stage) f
  simp only [Function.comp_def] at hReindex
  calc
    _ = Measure.sum f := by
      rw [positions, Measure.map_sum hAdvance.aemeasurable]
      simp_rw [hEach]
    _ = Measure.sum (fun q : Address d × Bool => f (routeEquiv stage q)) := hReindex.symm
    _ = Measure.sum (fun v : Address d => Measure.sum (fun port : Bool => f (destination stage v port, port))) := by
      rw [Measure.sum_sum]
      rfl
    _ = Measure.sum (fun v : Address d => Measure.sum (fun port : Bool =>
        (StationaryButterflyStep.snapshot input stage pair.val v port).map
          (fun packet => ((v, port), MarkedCampbell.departureEpoch packet)))) := by
      apply congrArg Measure.sum
      funext v
      exact per_switch_positions input stage pair v (fun port => hStrict _ port)
    _ = _ := by rw [Measure.sum_sum]; rfl
theorem regularOutput_strict (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) :
    StrictMono (StationaryButterflyStep.regularOutput input stage pair v port).time := by
  apply strictMono_int_of_lt_succ
  intro i
  have hSep := RoutedFifo.separated_selectedDeparture
    (StationaryButterflyStep.merged input stage pair.val.1 v).time (pair.val.2 v) port
    (pair.property v port).2 (pair.property v port).1 i
  change RoutedFifo.selectedDeparture (StationaryButterflyStep.merged input stage pair.val.1 v).time
      (pair.val.2 v) port i < RoutedFifo.selectedDeparture
      (StationaryButterflyStep.merged input stage pair.val.1 v).time (pair.val.2 v) port (i + 1)
  linarith

/-- Every actual native FIFO output stream is strictly ordered, on its
entire constructed regular-path sample space. -/
theorem native_output_strict {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample)
    (v : Address d) (port : Bool) :
    StrictMono ((NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.input.output sample v port).time := by
  cases n with
  | zero =>
      apply strictMono_int_of_lt_succ
      intro i
      change sample.val.2 v port i < sample.val.2 v port (i + 1)
      linarith [sample.property v port i]
  | succ n => exact regularOutput_strict _ ⟨n, by omega⟩ sample v port
end ButterflyQueues.RoutedDepartureFlow