module
public import ButterflyQueues.PacketJourneyTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.RoutedHopAccounting
open Butterfly TwoSidedMerge PacketJourneyStep
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

def taggedRecord (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.Sample d Ω) (v : Address d) (i : ℤ) : Bool × LittleLaw.PacketMark :=
  (pair.2 v i, ((StationaryButterflyStep.merged input stage pair.1 v).time i,
    StationaryButterflyStep.duration input stage (pair.2 v i) pair v i))

/-- The complete tagged packet measure partitions exactly into the two
physical output queues, without attaching choices to external identities. -/
theorem tagged_state (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.Sample d Ω) (v : Address d) :
    Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair v port).map
      (fun packet => (port, packet))) =
      Measure.sum (fun i : ℤ => Measure.dirac (taggedRecord input stage pair v i)) := by
  have hMap (port : Bool) : (StationaryButterflyStep.snapshot input stage pair v port).map
      (fun packet => (port, packet)) = Measure.sum (fun i : ℤ =>
        (MarkedCampbell.eventMeasure (StationaryButterflyStep.packets input stage port pair v i)).map
          (fun packet => (port, packet))) := by
    unfold StationaryButterflyStep.snapshot MarkedCampbell.countingMeasure
    exact Measure.map_sum (show AEMeasurable (fun packet : LittleLaw.PacketMark => (port, packet)) _ from
      (measurable_const.prodMk measurable_id).aemeasurable)
  simp_rw [hMap]
  rw [Measure.sum_comm]
  apply congrArg Measure.sum
  funext i
  rw [Measure.sum_bool]
  cases hMark : pair.2 v i <;>
    simp [StationaryButterflyStep.packets, hMark, MarkedCampbell.eventMeasure,
      taggedRecord]

/-- Merge ranks biject the two incoming packet-label streams with the
new local arrival labels, including simultaneous arrivals. -/
theorem merged_tagged_measure (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.Sample d Ω) (v : Address d) :
    Measure.sum (fun label : Bool × ℤ => Measure.dirac (taggedRecord input stage pair v
      (rank (StationaryButterflyStep.left input v pair.1)
        (StationaryButterflyStep.right input stage v pair.1) label))) =
      Measure.sum (fun i : ℤ => Measure.dirac (taggedRecord input stage pair v i)) := by
  let e := pointedLabels (StationaryButterflyStep.left input v pair.1)
    (StationaryButterflyStep.right input stage v pair.1)
  have hRank (label : Bool × ℤ) : rank (StationaryButterflyStep.left input v pair.1)
      (StationaryButterflyStep.right input stage v pair.1) label = e.symm label := by
    have h := rank_pointedLabels (StationaryButterflyStep.left input v pair.1)
      (StationaryButterflyStep.right input stage v pair.1) (e.symm label)
    simpa only [show pointedLabels (StationaryButterflyStep.left input v pair.1)
      (StationaryButterflyStep.right input stage v pair.1) = e from rfl, Equiv.apply_symm_apply] using h
  simp_rw [hRank]
  have hEq := Measure.sum_comp_equiv e.symm (fun i : ℤ => Measure.dirac (taggedRecord input stage pair v i))
  simpa only [Function.comp_def] using hEq
def forwardedRecord (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) : Bool × LittleLaw.PacketMark :=
  taggedRecord input stage pair.val (destination stage v port) (arrivalRank input stage pair.val.1 v port i)

theorem destination_destination (stage : Fin d) (v : Address d) (port : Bool) :
    destination stage (destination stage v port) port = v := by
  cases port <;> simp [destination]

theorem forwardedRecord_to_child (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    forwardedRecord input stage pair (destination stage v port) port i =
      taggedRecord input stage pair.val v (rank (StationaryButterflyStep.left input v pair.val.1)
        (StationaryButterflyStep.right input stage v pair.val.1) (port, i)) := by
  unfold forwardedRecord arrivalRank
  rw [destination_destination]

theorem forwardedRecord_arrival (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    (forwardedRecord input stage pair v port i).2.1 = (input.output pair.val.1 v port).time i :=
  arrivalRank_time input stage pair.val.1 v port i

theorem forwardedRecord_duration (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) (port : Bool) (i : ℤ) :
    (forwardedRecord input stage pair v port i).2.2 =
      (nextDeparture input stage pair v port i - (input.output pair.val.1 v port).time i).toNNReal := by
  change (RoutedFifo.waiting
    (StationaryButterflyStep.merged input stage pair.val.1 (destination stage v port)).time
      (pair.val.2 (destination stage v port)) (outgoingPort input stage pair v port i)
      (arrivalRank input stage pair.val.1 v port i) + 1).toNNReal = _
  unfold nextDeparture RoutedFifo.departure
  rw [arrivalRank_time]
  apply congrArg Real.toNNReal
  ring

/-- A full accounting bijection from the two incoming labelled streams
to the two actual routed output-queue packet measures. -/
theorem forwarded_label_measure (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d) :
    Measure.sum (fun label : Bool × ℤ => Measure.dirac
      (forwardedRecord input stage pair (destination stage v label.1) label.1 label.2)) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => (port, packet))) := by
  simp_rw [forwardedRecord_to_child]
  exact (merged_tagged_measure input stage pair.val v).trans (tagged_state input stage pair.val v).symm

/-- The same identity on actual incoming departure-time measures, rather
than an assumed abstract packet count. -/
theorem forwarded_time_measure (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.GoodSample input stage) (v : Address d)
    (hStrict : ∀ port, StrictMono (input.output pair.val.1 (destination stage v port) port).time) :
    Measure.sum (fun port : Bool => (countingMeasure (input.output pair.val.1 (destination stage v port) port)).map
      (fun t => forwardedRecord input stage pair (destination stage v port) port
        (PacketJourneyCovariance.packetIndex (input.output pair.val.1 (destination stage v port) port) t))) =
      Measure.sum (fun port : Bool => (StationaryButterflyStep.snapshot input stage pair.val v port).map
        (fun packet => (port, packet))) := by
  have hEach (port : Bool) := PacketJourneyTransport.countingMeasure_packetIndex_map
    (input.output pair.val.1 (destination stage v port) port) (hStrict port)
    (forwardedRecord input stage pair (destination stage v port) port)
  simp_rw [hEach]
  rw [Measure.sum_sum]
  exact forwarded_label_measure input stage pair v
end ButterflyQueues.RoutedHopAccounting