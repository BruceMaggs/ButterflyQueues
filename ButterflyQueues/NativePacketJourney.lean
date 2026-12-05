module
public import ButterflyQueues.PacketJourneyTransport
public import ButterflyQueues.NativePacketMarginals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativePacketJourney
open Butterfly StationaryPacketHistory PacketJourneyTransport
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

/-- Follow a first-level packet record through the same physical
stationary FIFO prefix, retaining its actual output location and epoch. -/
def journey : (n : ℕ) → (hn : n < d) →
    (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample →
      (Address d × Bool) → LittleLaw.PacketMark → Position d
  | 0, _, _, root, packet => (root, MarkedCampbell.departureEpoch packet)
  | n + 1, hn, sample, root, packet =>
      let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin d := ⟨n, by omega⟩
      advance old.base.input stage sample
        (journey n (by omega) (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)

theorem measurable_journey (n : ℕ) (hn : n < d) (root : Address d × Bool) :
    Measurable (fun data : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample × LittleLaw.PacketMark =>
      journey hr hp hp' hLoad n hn data.1 root data.2) := by
  induction n with
  | zero => exact measurable_const.prodMk (MarkedCampbell.measurable_departureEpoch.comp measurable_snd)
  | succ n ih =>
      let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin d := ⟨n, by omega⟩
      have hPrevious := (ih (by omega)).comp
        ((StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).measurable.prodMap measurable_id)
      have hPack := measurable_fst.prodMk hPrevious
      have hResult := (measurable_advance old.base.input stage).comp hPack
      simp only [Function.comp_def, Prod.map, id_eq] at hResult
      change Measurable (fun data : (StationaryLayerClosure.next hr hp hp' hLoad old.base stage).Sample × LittleLaw.PacketMark =>
        advance old.base.input stage data.1 (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage data.1) root data.2))
      with_reducible exact hResult

theorem journey_covariance (n : ℕ) (hn : n < d) (root : Address d × Bool)
    (h : ℝ) (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample)
    (packet : LittleLaw.PacketMark) :
    journey hr hp hp' hLoad n hn
      ((NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.input.timeShift h sample)
      root (MarkedCampbell.translate h packet) =
      translatePosition h (journey hr hp hp' hLoad n hn sample root packet) := by
  induction n with
  | zero =>
      apply Prod.ext
      · rfl
      · change h + packet.1 + (packet.2 : ℝ) = packet.1 + (packet.2 : ℝ) + h
        ring
  | succ n ih =>
      let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin d := ⟨n, by omega⟩
      have hProjection (sample : (JointStationaryNetwork.next hr hp hp' hLoad old stage).base.Sample) :
          StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage
            (StationaryButterflyStep.goodTimeShift old.base.input stage h sample) =
          old.base.input.timeShift h (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) :=
        StationaryLayerClosure.nextProjection_timeShift hr hp hp' hLoad old.base stage h sample
      change advance old.base.input stage (StationaryButterflyStep.goodTimeShift old.base.input stage h sample)
        (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage
            (StationaryButterflyStep.goodTimeShift old.base.input stage h sample)) root (MarkedCampbell.translate h packet)) = _
      rw [hProjection, ih]
      exact advance_covariance old.base.input stage h sample _

variable {hr hp hp' hLoad}

theorem packet_departure_in_output (events : Measure LittleLaw.PacketMark) (a : TwoSidedMerge.Stream)
    (hOutput : events.map MarkedCampbell.departureEpoch = TwoSidedMerge.countingMeasure a) :
    ∀ᵐ packet ∂events, MarkedCampbell.departureEpoch packet ∈ Set.range a.time := by
  have hRange : MeasurableSet (Set.range a.time) := (Set.countable_range a.time).measurableSet
  apply (ae_map_iff MarkedCampbell.measurable_departureEpoch.aemeasurable hRange).mp
  rw [hOutput]
  apply Measure.ae_sum_iff.mpr
  intro i
  exact (ae_dirac_iff hRange).mpr (Set.mem_range_self i)

/-- The retained birth record follows actual physical output events at
every finite prefix, rather than a separately postulated tagged process. -/
theorem journey_output_event (n : ℕ) (hn : n < d) (root : Address d × Bool) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.measure,
      ∀ᵐ packet ∂(native hr hp hp' hLoad n hn).events sample 0 root,
        (journey hr hp hp' hLoad n hn sample root packet).2 ∈ Set.range
          ((NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.input.output sample
            (journey hr hp hp' hLoad n hn sample root packet).1.1
            (journey hr hp hp' hLoad n hn sample root packet).1.2).time := by
  cases n with
  | zero =>
      filter_upwards [AlmostSureMeasureIdentity.native_output_measures hr hp hp' hLoad 0 hn] with sample hSample
      exact packet_departure_in_output _ _ (hSample root.1 root.2).symm
  | succ n =>
      exact Eventually.of_forall (fun sample => Eventually.of_forall (fun packet => advance_output_event _ _ sample _))

/-- Adding a service level adds at least one unit to each actual packet's
delay, on the original stationary marked source/routing law. -/
theorem journey_one_step_release (n : ℕ) (hn : n + 1 < d) (root : Address d × Bool) :
    let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin d := ⟨n, by omega⟩
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.measure,
      ∀ᵐ packet ∂(native hr hp hp' hLoad (n + 1) hn).events sample 0 root,
        (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet).2 + 1 ≤
        (journey hr hp hp' hLoad (n + 1) hn sample root packet).2 := by
  dsimp only
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae
    (journey_output_event (hr := hr) (hp := hp) (hp' := hp') (hLoad := hLoad) n (by omega) root)
  filter_upwards [hOld] with sample hSample
  have hRoot : (native hr hp hp' hLoad (n + 1) hn).events sample 0 root =
      (native hr hp hp' hLoad n (by omega)).events
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) 0 root := by
    change (if 0 = old.length then _ else _) = _
    rw [ite_eq_right (by rw [NativeFifoHistory.reference_length]; omega)]
  rw [hRoot]
  filter_upwards [hSample] with packet hPacket
  exact advance_release old.base.input stage sample _ hPacket
end ButterflyQueues.NativePacketJourney