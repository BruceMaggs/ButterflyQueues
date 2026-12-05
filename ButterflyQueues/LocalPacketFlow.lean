module
public import ButterflyQueues.RoutedDepartureFlow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.LocalPacketFlow
open Butterfly TwoSidedMerge PacketJourneyStep PacketJourneyCovariance PacketJourneyTransport RoutedHopAccounting RoutedDepartureFlow
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

abbrev TaggedPacket (d : ℕ) := (Address d × Bool) × LittleLaw.PacketMark

def localRecord (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (packet : Position d) : TaggedPacket d :=
  let next := advance input stage pair packet
  (next.1, (packet.2, (next.2 - packet.2).toNNReal))

theorem measurable_localRecord (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d) :
    Measurable (fun data : StationaryButterflyStep.GoodSample input stage × Position d =>
      localRecord input stage data.1 data.2) := by
  have hAdvance := measurable_advance input stage
  exact (measurable_fst.comp hAdvance).prodMk
    ((measurable_snd.comp measurable_snd).prodMk
      (((measurable_snd.comp hAdvance).sub (measurable_snd.comp measurable_snd)).real_toNNReal))

theorem localRecord_at_event (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool)
    (hStrict : StrictMono (input.output pair.val.1 v port).time) (i : ℤ) :
    localRecord input stage pair ((v, port), (input.output pair.val.1 v port).time i) =
      ((destination stage v port, (forwardedRecord input stage pair v port i).1),
        (forwardedRecord input stage pair v port i).2) := by
  unfold localRecord advance hop
  rw [packetIndex_at_event _ hStrict i]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact (forwardedRecord_arrival input stage pair v port i).symm
    · exact (forwardedRecord_duration input stage pair v port i).symm

def tagAddress (v : Address d) (tag : Bool × LittleLaw.PacketMark) : TaggedPacket d := ((v, tag.1), tag.2)

theorem measurable_tagAddress (v : Address d) : Measurable (tagAddress v) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

theorem forwarded_label_packets (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) :
    Measure.sum (fun label : Bool × ℤ => Measure.dirac (tagAddress v
      (forwardedRecord input stage pair (destination stage v label.1) label.1 label.2))) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => ((v, port), packet))) := by
  have hMap := congrArg (fun M : Measure (Bool × LittleLaw.PacketMark) => M.map (tagAddress v))
    (forwarded_label_measure input stage pair v)
  rw [Measure.map_sum (measurable_tagAddress v).aemeasurable,
    Measure.map_sum (measurable_tagAddress v).aemeasurable] at hMap
  simp_rw [Measure.map_dirac' (measurable_tagAddress v)] at hMap
  have hRight (port : Bool) :
      ((StationaryButterflyStep.snapshot input stage pair.val v port).map (fun packet => (port, packet))).map (tagAddress v) =
      (StationaryButterflyStep.snapshot input stage pair.val v port).map (fun packet => ((v, port), packet)) := by
    rw [Measure.map_map (measurable_tagAddress v) (show Measurable (fun packet : LittleLaw.PacketMark => (port, packet)) from
      measurable_const.prodMk measurable_id)]
    rfl
  simp_rw [hRight] at hMap
  exact hMap

theorem per_switch_local (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d)
    (hStrict : ∀ port, StrictMono (input.output pair.val.1 (destination stage v port) port).time) :
    Measure.sum (fun port : Bool => (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
      (fun t => localRecord input stage pair ((destination stage v port, port), t))) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => ((v, port), packet))) := by
  have hEach (port : Bool) :
      (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
        (fun t => localRecord input stage pair ((destination stage v port, port), t)) =
      Measure.sum (fun i : ℤ => Measure.dirac (tagAddress v
        (forwardedRecord input stage pair (destination stage v port) port i))) := by
    have hPack : Measurable (fun t : ℝ => (pair, (((destination stage v port, port), t) : Position d))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun t : ℝ => localRecord input stage pair ((destination stage v port, port), t)) := by
      have hResult := (measurable_localRecord input stage).comp hPack
      simpa only [Function.comp_def] using hResult
    rw [countingMeasure, Measure.map_sum hm.aemeasurable]
    apply congrArg Measure.sum
    funext i
    rw [Measure.map_dirac' hm, localRecord_at_event input stage pair _ port (hStrict port) i,
      destination_destination]
    rfl
  simp_rw [hEach]
  rw [Measure.sum_sum]
  exact forwarded_label_packets input stage pair v

def records (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) : Measure (TaggedPacket d) :=
  Measure.sum (fun q : Address d × Bool => (StationaryButterflyStep.snapshot input stage pair.val q.1 q.2).map
    (fun packet => (q, packet)))
/-- Complete one-level physical conservation of packet output locations
and departure epochs, preserving the actual butterfly wiring and routing. -/
theorem positions_localRecords (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage)
    (hStrict : ∀ v port, StrictMono (input.output pair.val.1 v port).time) :
    (positions input pair.val.1).map (localRecord input stage pair) = records input stage pair := by
  have hAdvance : Measurable (localRecord input stage pair) :=
    (measurable_localRecord input stage).comp measurable_prodMk_left
  let f : (Address d × Bool) → Measure (TaggedPacket d) := fun q =>
    (countingMeasure (input.output pair.val.1 q.1 q.2)).map (fun t => localRecord input stage pair (q, t))
  have hEach (q : Address d × Bool) :
      ((countingMeasure (input.output pair.val.1 q.1 q.2)).map (fun t => (q, t))).map (localRecord input stage pair) = f q := by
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
          (fun packet => ((v, port), packet)))) := by
      apply congrArg Measure.sum
      funext v
      exact per_switch_local input stage pair v (fun port => hStrict _ port)
    _ = _ := by rw [Measure.sum_sum]; rfl
def translateTagged (h : ℝ) (packet : TaggedPacket d) : TaggedPacket d :=
  (packet.1, MarkedCampbell.translate h packet.2)

theorem localRecord_covariance (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (h : ℝ) (pair : StationaryButterflyStep.GoodSample input stage) (packet : Position d) :
    localRecord input stage (StationaryButterflyStep.goodTimeShift input stage h pair) (translatePosition h packet) =
      translateTagged h (localRecord input stage pair packet) := by
  have hAdvance := advance_covariance input stage h pair packet
  have hQ := congrArg (fun position : Position d => position.1) hAdvance
  have hTime := congrArg (fun position : Position d => position.2) hAdvance
  simp only [translatePosition] at hQ hTime
  apply Prod.ext
  · change (advance input stage (StationaryButterflyStep.goodTimeShift input stage h pair) (translatePosition h packet)).1 = _
    exact hQ
  · apply Prod.ext
    · change packet.2 + h = h + packet.2
      ring
    · change ((advance input stage (StationaryButterflyStep.goodTimeShift input stage h pair) (translatePosition h packet)).2 -
          (packet.2 + h)).toNNReal = ((advance input stage pair packet).2 - packet.2).toNNReal
      change ((advance input stage (StationaryButterflyStep.goodTimeShift input stage h pair) (packet.1, packet.2 + h)).2 - (packet.2 + h)).toNNReal = _
      rw [hTime]
      apply congrArg Real.toNNReal
      ring
end ButterflyQueues.LocalPacketFlow