module
public import ButterflyQueues.RoutedDepartureFlow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativeJourneyMarginals
open Butterfly StationaryPacketHistory NativePacketJourney PacketJourneyTransport RoutedDepartureFlow
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

def rootPositions (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample) : Measure (Position d) :=
  Measure.sum (fun root : Address d × Bool => ((native hr hp hp' hLoad n hn).events sample 0 root).map
    (fun packet => journey hr hp hp' hLoad n hn sample root packet))

def lastPositions (n : ℕ) (hn : n < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.Sample) : Measure (Position d) :=
  Measure.sum (fun q : Address d × Bool => ((native hr hp hp' hLoad n hn).events sample n q).map
    (fun packet => (q, MarkedCampbell.departureEpoch packet)))

theorem lastPositions_eq_output (n : ℕ) (hn : n < d) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.measure,
      lastPositions hr hp hp' hLoad n hn sample =
        positions (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.input sample := by
  filter_upwards [AlmostSureMeasureIdentity.native_output_measures hr hp hp' hLoad n hn] with sample hSample
  apply congrArg Measure.sum
  funext q
  rw [hSample q.1 q.2, Measure.map_map
    (show Measurable (fun t : ℝ => (q, t)) from measurable_const.prodMk measurable_id)
    MarkedCampbell.measurable_departureEpoch]
  rfl

theorem root_events_next (n : ℕ) (hn : n + 1 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample)
    (root : Address d × Bool) :
    (native hr hp hp' hLoad (n + 1) hn).events sample 0 root =
      (native hr hp hp' hLoad n (by omega)).events
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad
          (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference.base ⟨n, by omega⟩ sample) 0 root := by
  change (if 0 = (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
  rw [ite_eq_right (by rw [NativeFifoHistory.reference_length]; omega)]

theorem rootPositions_next (n : ℕ) (hn : n + 1 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) :
    let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin d := ⟨n, by omega⟩
    rootPositions hr hp hp' hLoad (n + 1) hn sample =
      (rootPositions hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample)).map
        (advance old.base.input stage sample) := by
  dsimp only
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  have hAdvance : Measurable (advance old.base.input stage sample) :=
    (measurable_advance old.base.input stage).comp measurable_prodMk_left
  rw [rootPositions, rootPositions, Measure.map_sum hAdvance.aemeasurable]
  apply congrArg Measure.sum
  funext root
  rw [root_events_next hr hp hp' hLoad n hn sample root,
    Measure.map_map hAdvance (show Measurable (fun packet => journey hr hp hp' hLoad n (by omega)
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet) from
      (measurable_journey hr hp hp' hLoad n (by omega) root).comp measurable_prodMk_left)]
  rfl

theorem lastPositions_next (n : ℕ) (hn : n + 1 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) :
    lastPositions hr hp hp' hLoad (n + 1) hn sample =
      departureRecords (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference.base.input ⟨n, by omega⟩ sample := by
  apply congrArg Measure.sum
  funext q
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  change (if n + 1 = old.length then StationaryButterflyStep.snapshot old.base.input stage sample.val q.1 q.2
    else (native hr hp hp' hLoad n (by omega)).events
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) (n + 1) q).map
      (fun packet => (q, MarkedCampbell.departureEpoch packet)) = _
  rw [ite_eq_left (NativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)).symm]
/-- Complete physical marginal identification: pushing all original
external birth records through their actual journeys yields exactly the
native network's indexed output location/time measure. -/
theorem journey_output_measure (n : ℕ) (hn : n < d) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.measure,
      rootPositions hr hp hp' hLoad n hn sample =
        positions (NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.input sample := by
  induction n with
  | zero => exact lastPositions_eq_output hr hp hp' hLoad 0 hn
  | succ n ih =>
      let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin d := ⟨n, by omega⟩
      have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae (ih (by omega))
      filter_upwards [hOld, lastPositions_eq_output hr hp hp' hLoad (n + 1) hn] with sample hPrevious hOutput
      change rootPositions hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) =
        positions old.base.input (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) at hPrevious
      calc
        _ = (rootPositions hr hp hp' hLoad n (by omega)
            (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample)).map
            (advance old.base.input stage sample) := rootPositions_next hr hp hp' hLoad n hn sample
        _ = (positions old.base.input sample.val.1).map (advance old.base.input stage sample) := by rw [hPrevious]; rfl
        _ = departureRecords old.base.input stage sample := positions_advance old.base.input stage sample
          (fun v port => native_output_strict hr hp hp' hLoad n (by omega) sample.val.1 v port)
        _ = lastPositions hr hp hp' hLoad (n + 1) hn sample := (lastPositions_next hr hp hp' hLoad n hn sample).symm
        _ = _ := hOutput
end ButterflyQueues.NativeJourneyMarginals