module
public import ButterflyQueues.SlottedStationarity
public import ButterflyQueues.RoutedFifoBoundedRecursion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedPhysicalService
open SlottedTime SlottedStationaryRecords SlottedStationarity

/-- Equality of actual local packet records, not merely an equality of means.
Input arrivals retain their asynchronous timestamps; downstream arrivals are
rounded. In each case the departure is the rounded physical completion. -/
theorem rounded_packets (c : Clock) (input : Bool) (a departure : ℤ → ℝ)
    (hRelease : ∀ i, a i ≤ departure i) :
    rounded c input (MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets a departure)) =
      MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets
        (fun i => if input then a i else c.next (a i)) (c.next ∘ departure)) := by
  unfold rounded MarkedCampbell.countingMeasure
  rw [Measure.map_sum (measurable_roundPacket c input).aemeasurable]
  apply congrArg Measure.sum
  funext i
  simp only [BilateralFifoPopulation.packets, MarkedCampbell.eventMeasure, Sum.elim_inr,
    Measure.map_dirac' (measurable_roundPacket c input)]
  congr 1
  have hDuration : ((departure i - a i).toNNReal : ℝ) = departure i - a i :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (hRelease i))
  unfold roundPacket birth endpoint
  simp only [hDuration, add_sub_cancel, Function.comp_apply]

 theorem routed_records (c : Clock) (input : Bool) (a : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port)
    (hRelease : ∀ i, a (BilateralSelection.index marks port i) ≤ RoutedFifo.selectedDeparture a marks port i) :
    rounded c input (MarkedCampbell.countingMeasure (RoutedFifoPacketAccounting.packets a marks port)) =
      MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets
        (fun i => if input then a (BilateralSelection.index marks port i) else
          c.next (a (BilateralSelection.index marks port i))) (c.next ∘ RoutedFifo.selectedDeparture a marks port)) := by
  rw [← RoutedFifoPacketAccounting.selected_packets a marks port hRec]
  exact rounded_packets c input _ _ hRelease

/-- Every good downstream native sample supplies the finite-past conditions
needed for physical service. There is no extra stability or recurrence premise. -/
theorem next_service {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (upstream : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : StationaryButterflyStep.GoodSample upstream stage) (c : Clock)
    (v : Butterfly.Address d) (port : Bool) (i : ℤ) :
    c.next (RoutedFifo.selectedDeparture (StationaryButterflyStep.merged upstream stage sample.val.1 v).time
      (sample.val.2 v) port (i + 1)) =
      max (c.next ((StationaryButterflyStep.merged upstream stage sample.val.1 v).time
          (BilateralSelection.index (sample.val.2 v) port (i + 1))))
        (c.next (RoutedFifo.selectedDeparture (StationaryButterflyStep.merged upstream stage sample.val.1 v).time
          (sample.val.2 v) port i)) + 1 := by
  let a := (StationaryButterflyStep.merged upstream stage sample.val.1 v).time
  let m := sample.val.2 v
  have hb : ∀ i, BddAbove (Set.range (Loynes.pastSum (RoutedFifo.increment a m port) i)) :=
    (sample.property v port).2
  exact bilateral_fifo_rounding c (fun i => a (BilateralSelection.index m port i))
    (RoutedFifo.selectedDeparture a m port)
    (RoutedFifo.selectedDeparture_recursion_of_bounded a m port
      (StationaryButterflyStep.merged upstream stage sample.val.1 v).ordered hb (sample.property v port).1) i

 theorem next_records {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (upstream : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (sample : StationaryButterflyStep.GoodSample upstream stage) (c : Clock)
    (v : Butterfly.Address d) (port : Bool) :
    rounded c false (StationaryButterflyStep.snapshot upstream stage sample.val v port) =
      MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets
        (fun i => c.next ((StationaryButterflyStep.merged upstream stage sample.val.1 v).time
          (BilateralSelection.index (sample.val.2 v) port i)))
        (c.next ∘ RoutedFifo.selectedDeparture (StationaryButterflyStep.merged upstream stage sample.val.1 v).time
          (sample.val.2 v) port)) := by
  rw [show StationaryButterflyStep.snapshot upstream stage sample.val v port =
      MarkedCampbell.countingMeasure (RoutedFifoPacketAccounting.packets
        (StationaryButterflyStep.merged upstream stage sample.val.1 v).time (sample.val.2 v) port) from rfl]
  apply routed_records c false _ _ port (sample.property v port).1
  intro i
  let j := BilateralSelection.index (sample.val.2 v) port i
  have hw := Loynes.backwardWorkload_nonneg _ j ((sample.property v port).2 j)
  change 0 ≤ RoutedFifo.waiting (StationaryButterflyStep.merged upstream stage sample.val.1 v).time
    (sample.val.2 v) port j at hw
  change (StationaryButterflyStep.merged upstream stage sample.val.1 v).time j ≤
    (StationaryButterflyStep.merged upstream stage sample.val.1 v).time j +
      RoutedFifo.waiting (StationaryButterflyStep.merged upstream stage sample.val.1 v).time (sample.val.2 v) port j + 1
  linarith

/-- Actual first-level records, including synchronization time, coincide
with the lifetimes of the source-driven slotted FIFO queue. -/
theorem first_records {rate : NNReal} (hr : 0 < rate) (pair : StationaryFirstLevel.Sample × ℝ)
    (hg : FirstLevelSourceRegularity.Regular rate pair) (c : Clock) (port : Bool) :
    rounded c true (StationaryFirstLevel.state pair port) =
      MarkedCampbell.countingMeasure (BilateralFifoPopulation.packets
        (fun i => FirstLevelDepartureStreams.arrival pair.1 pair.2
          (BilateralSelection.index (FirstLevelDepartureStreams.marks pair.1) port i))
        (c.next ∘ RoutedFifo.selectedDeparture (FirstLevelDepartureStreams.arrival pair.1 pair.2)
          (FirstLevelDepartureStreams.marks pair.1) port)) := by
  change rounded c true (MarkedCampbell.countingMeasure (StationaryFirstLevel.packets port pair)) = _
  rw [RoutedFifoPacketAccounting.first_packets_eq]
  apply routed_records c true _ _ port (hg.2.2.2 port).2
  intro i
  let j := BilateralSelection.index (FirstLevelDepartureStreams.marks pair.1) port i
  have hs : RoutedFifo.Stable (FirstLevelDepartureStreams.arrival pair.1 pair.2)
      (FirstLevelDepartureStreams.marks pair.1) port := by
    intro j
    rw [FirstLevelDepartureStreams.increment_eq]
    exact (hg.2.2.2 port).1 j
  have hn := RoutedFifo.waiting_nonneg _ _ _ hs j
  change FirstLevelDepartureStreams.arrival pair.1 pair.2 j ≤
    FirstLevelDepartureStreams.arrival pair.1 pair.2 j +
      RoutedFifo.waiting (FirstLevelDepartureStreams.arrival pair.1 pair.2) (FirstLevelDepartureStreams.marks pair.1) port j + 1
  linarith

 theorem first_service {rate : NNReal} (hr : 0 < rate) (pair : StationaryFirstLevel.Sample × ℝ)
    (hg : FirstLevelSourceRegularity.Regular rate pair) (c : Clock) (port : Bool) (i : ℤ) :
    c.next (RoutedFifo.selectedDeparture (FirstLevelDepartureStreams.arrival pair.1 pair.2)
      (FirstLevelDepartureStreams.marks pair.1) port (i + 1)) =
      max (c.next (FirstLevelDepartureStreams.arrival pair.1 pair.2
        (BilateralSelection.index (FirstLevelDepartureStreams.marks pair.1) port (i + 1))))
      (c.next (RoutedFifo.selectedDeparture (FirstLevelDepartureStreams.arrival pair.1 pair.2)
        (FirstLevelDepartureStreams.marks pair.1) port i)) + 1 := by
  have hs : RoutedFifo.Stable (FirstLevelDepartureStreams.arrival pair.1 pair.2)
      (FirstLevelDepartureStreams.marks pair.1) port := by
    intro j
    rw [FirstLevelDepartureStreams.increment_eq]
    exact (hg.2.2.2 port).1 j
  exact routed_service c _ _ port (FirstLevelSourceRegularity.stream hr pair hg).ordered hs (hg.2.2.2 port).2 i

/-- Rounding never changes the actual external arrival point measure. -/
theorem input_births (c : Clock) (events : Measure LittleLaw.PacketMark) :
    (rounded c true events).map Prod.fst = events.map Prod.fst := by
  rw [rounded, Measure.map_map measurable_fst (measurable_roundPacket c true)]
  congr 1

end ButterflyQueues.SlottedPhysicalService


