module
public import ButterflyQueues.LocalPacketFlow
public import ButterflyQueues.NativeJourneyMarginals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativeLocalMarginals
open Butterfly StationaryPacketHistory NativePacketJourney PacketJourneyTransport
open NativeJourneyMarginals LocalPacketFlow
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

def rootLocalRecords (n : ℕ) (hn : n + 1 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) :
    Measure (TaggedPacket d) :=
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  Measure.sum (fun root : Address d × Bool =>
    ((native hr hp hp' hLoad (n + 1) hn).events sample 0 root).map
      (fun packet => localRecord old.base.input stage sample
        (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet)))

theorem rootLocalRecords_eq_map (n : ℕ) (hn : n + 1 < d)
    (sample : (NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.Sample) :
    let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    let stage : Fin d := ⟨n, by omega⟩
    rootLocalRecords hr hp hp' hLoad n hn sample =
      (rootPositions hr hp hp' hLoad n (by omega)
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample)).map
        (localRecord old.base.input stage sample) := by
  dsimp only
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  have hLocal : Measurable (localRecord old.base.input stage sample) :=
    (measurable_localRecord old.base.input stage).comp measurable_prodMk_left
  rw [rootLocalRecords, rootPositions, Measure.map_sum hLocal.aemeasurable]
  apply congrArg Measure.sum
  funext root
  rw [root_events_next hr hp hp' hLoad n hn sample root,
    Measure.map_map hLocal (show Measurable (fun packet => journey hr hp hp' hLoad n (by omega)
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet) from
      (measurable_journey hr hp hp' hLoad n (by omega) root).comp measurable_prodMk_left)]
  rfl

theorem journey_local_measure (n : ℕ) (hn : n + 1 < d) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad (n + 1) hn).reference.base.measure,
      rootLocalRecords hr hp hp' hLoad n hn sample =
        Measure.sum (fun q : Address d × Bool =>
          ((native hr hp hp' hLoad (n + 1) hn).events sample (n + 1) q).map
            (fun packet => (q, packet))) := by
  let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
  let stage : Fin d := ⟨n, by omega⟩
  have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae
    (journey_output_measure hr hp hp' hLoad n (by omega))
  filter_upwards [hOld] with sample hPrevious
  change rootPositions hr hp hp' hLoad n (by omega)
    (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) =
    RoutedDepartureFlow.positions old.base.input
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) at hPrevious
  rw [rootLocalRecords_eq_map hr hp hp' hLoad n hn sample, hPrevious]
  change (RoutedDepartureFlow.positions old.base.input sample.val.1).map
    (localRecord old.base.input stage sample) = _
  rw [positions_localRecords old.base.input stage sample
    (fun v port => RoutedDepartureFlow.native_output_strict hr hp hp' hLoad n (by omega) sample.val.1 v port)]
  apply congrArg Measure.sum
  funext q
  change _ = (if n + 1 = old.length then StationaryButterflyStep.snapshot old.base.input stage sample.val q.1 q.2
    else (native hr hp hp' hLoad n (by omega)).events
      (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) (n + 1) q).map
      (fun packet => (q, packet))
  rw [ite_eq_left (NativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)).symm]
end ButterflyQueues.NativeLocalMarginals