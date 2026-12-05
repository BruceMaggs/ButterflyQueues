module
public import ButterflyQueues.BilateralFifoPopulation
public import ButterflyQueues.RoutedQueueRestriction
public import ButterflyQueues.MarkedWorkload
public import ButterflyQueues.StationaryQueueWorkload
public import ButterflyQueues.FirstLevelSourceRegularity
public import ButterflyQueues.StationaryLayerClosure
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.RoutedFifoPacketAccounting
open TailCoupling TwoSidedMerge

def packets (a : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool) (i : ℤ) : Unit ⊕ LittleLaw.PacketMark :=
  if marks i = port then Sum.inr (a i, (RoutedFifo.waiting a marks port i + 1).toNNReal)
  else Sum.inl ()

theorem selected_packets (a : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port) :
    MarkedCampbell.countingMeasure
      (BilateralFifoPopulation.packets (fun i => a (BilateralSelection.index marks port i))
        (RoutedFifo.selectedDeparture a marks port)) =
      MarkedCampbell.countingMeasure (packets a marks port) := by
  unfold MarkedCampbell.countingMeasure
  trans Measure.sum (fun i => if marks i = port then
    MarkedCampbell.eventMeasure (BilateralFifoPopulation.packets a (RoutedFifo.departure a marks port) i) else 0)
  · exact BilateralSelection.sum_selected marks port hRec
      (fun i => MarkedCampbell.eventMeasure (BilateralFifoPopulation.packets a (RoutedFifo.departure a marks port) i))
  · apply congrArg Measure.sum
    funext i
    by_cases h : marks i = port
    · simp only [h, ite_true, packets, BilateralFifoPopulation.packets, RoutedFifo.departure]
      congr 3
      apply congrArg Real.toNNReal
      ring
    · simp [packets, h, MarkedCampbell.eventMeasure]

/-- Concrete local packet durations used in each stationary layer are
exactly the lifetimes of that port's own FIFO arrival subsequence. -/
theorem population_eq_workload (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hStable : RoutedFifo.Stable a.time marks port) (hRec : BilateralSelection.Recurs marks port) (t : ℝ) :
    (∫⁻ packet, LittleLaw.presentAt t packet ∂MarkedCampbell.countingMeasure (packets a.time marks port)) =
      FifoPopulationAccounting.countOfWork (bilateralWorkload
        (RoutedQueueRestriction.selected a marks port hRec).time
        (RoutedFifo.selectedDeparture a.time marks port) t) := by
  rw [← selected_packets a.time marks port hRec,
    MarkedCampbell.lintegral_countingMeasure]
  · exact BilateralFifoPopulation.packet_population_eq_workload
      (RoutedQueueRestriction.selected a marks port hRec)
      (RoutedQueueRestriction.departureStream a marks port hStable hRec)
      (RoutedQueueRestriction.release a marks port hStable hRec)
      (RoutedFifo.selectedDeparture_recursion a.time marks port a.ordered hStable hRec) t
  · classical
    have hEq : LittleLaw.presentAt t = (fun packet : LittleLaw.PacketMark =>
        if packet.1 ≤ t ∧ t < packet.1 + (packet.2 : ℝ) then (1 : ENNReal) else 0) := by
      funext packet
      rw [LittleLaw.presentAt, Set.indicator_apply]
      rfl
    rw [hEq]
    exact Measurable.ite
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add
          (measurable_coe_nnreal_real.comp measurable_snd)))) measurable_const measurable_const
variable {dimension : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem downstream_packets_eq (input : StationaryButterflyStep.Input dimension Ω μ)
    (stage : Fin dimension) (pair : StationaryButterflyStep.Sample dimension Ω)
    (address : Butterfly.Address dimension) (port : Bool) :
    StationaryButterflyStep.packets input stage port pair address =
      packets (StationaryButterflyStep.merged input stage pair.1 address).time (pair.2 address) port := rfl

/-- Exact physical packet accounting for an actual downstream butterfly
queue, on every stable path of the constructed process. -/
theorem downstream_population_eq (input : StationaryButterflyStep.Input dimension Ω μ)
    (stage : Fin dimension) (pair : StationaryButterflyStep.GoodSample input stage)
    (address : Butterfly.Address dimension) (port : Bool)
    (hStable : RoutedFifo.Stable (StationaryButterflyStep.merged input stage pair.val.1 address).time
      (pair.val.2 address) port) (t : ℝ) :
    (∫⁻ packet, LittleLaw.presentAt t packet ∂StationaryButterflyStep.snapshot input stage pair.val address port) =
      FifoPopulationAccounting.countOfWork (StationaryButterflyStep.queueWorkload input stage pair t (address, port)) := by
  change (∫⁻ packet, LittleLaw.presentAt t packet ∂MarkedCampbell.countingMeasure
    (StationaryButterflyStep.packets input stage port pair.val address)) = _
  rw [downstream_packets_eq]
  exact population_eq_workload _ _ port hStable (pair.property address port).1 t
theorem first_packets_eq (pair : StationaryFirstLevel.Sample × ℝ) (port : Bool) :
    StationaryFirstLevel.packets port pair = packets
      (FirstLevelDepartureStreams.arrival pair.1 pair.2) (FirstLevelDepartureStreams.marks pair.1) port := by
  have hWaiting (i : ℤ) : RoutedFifo.waiting (FirstLevelDepartureStreams.arrival pair.1 pair.2)
      (FirstLevelDepartureStreams.marks pair.1) port i = StationaryFirstLevel.waiting port pair.1 i := by
    unfold RoutedFifo.waiting StationaryFirstLevel.waiting
    rw [FirstLevelDepartureStreams.increment_eq]
  funext i
  unfold StationaryFirstLevel.packets packets StationaryFirstLevel.duration
  rw [hWaiting]
  rfl

/-- The retained first-level marked state also counts the actual FIFO
packets. This closes the packet/workload identification at the network's root. -/
theorem first_population_eq {rate : NNReal} (hr : 0 < rate)
    (pair : StationaryFirstLevel.Sample × ℝ) (hRegular : FirstLevelSourceRegularity.Regular rate pair)
    (port : Bool) (t : ℝ) :
    (∫⁻ packet, LittleLaw.presentAt t packet ∂StationaryFirstLevel.state pair port) =
      FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (StationaryFirstLevel.state pair port) t) := by
  let a := FirstLevelSourceRegularity.stream hr pair hRegular
  let marks := FirstLevelDepartureStreams.marks pair.1
  have hStable : RoutedFifo.Stable a.time marks port := by
    intro i
    change Tendsto (Loynes.pastSum (RoutedFifo.increment
      (FirstLevelDepartureStreams.arrival pair.1 pair.2) marks port) i) atTop atBot
    rw [FirstLevelDepartureStreams.increment_eq]
    exact (hRegular.2.2.2 port).1 i
  have hRec : BilateralSelection.Recurs marks port := (hRegular.2.2.2 port).2
  change (∫⁻ packet, LittleLaw.presentAt t packet ∂MarkedCampbell.countingMeasure
    (StationaryFirstLevel.packets port pair)) = _
  rw [first_packets_eq, MarkedWorkload.firstLevel_workload_eq pair.1 pair.2 port hRec (hRegular.2.2.2 port).1 t]
  exact population_eq_workload a marks port hStable hRec t
/-- The physical packet identification holds almost surely for every
constructed downstream extension. Its drift is proved from the existing
layer's rate invariant and the original fresh independent routing law. -/
theorem ae_next_population_eq {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : StationaryLayerClosure.Layer dimension rate p) (stage : Fin dimension) :
    ∀ᵐ pair ∂StationaryButterflyStep.goodLaw old.input stage p,
      ∀ address port t,
      (∫⁻ packet, LittleLaw.presentAt t packet ∂StationaryButterflyStep.snapshot old.input stage pair.val address port) =
        FifoPopulationAccounting.countOfWork (StationaryButterflyStep.queueWorkload old.input stage pair t (address, port)) := by
  have hFull := StationaryButterflyStep.ae_good old.input stage hr p hp hp' hLoad old.rates
  have hInclude := FullMeasureSubtype.inclusion_preserving
    (StationaryButterflyStep.measurableSet_good old.input stage) hFull
  have hDrift := hInclude.quasiMeasurePreserving.ae
    (StationaryButterflyStep.backward_drift_of_output_rates old.input stage hr p hp hp' hLoad old.rates)
  filter_upwards [hDrift] with pair hPair
  intro address port t
  exact downstream_population_eq old.input stage pair address port (hPair address port) t
end ButterflyQueues.RoutedFifoPacketAccounting