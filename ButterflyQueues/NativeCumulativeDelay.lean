module
public import ButterflyQueues.StationaryPacketImage
public import ButterflyQueues.NativePacketJourney
public import ButterflyQueues.NativeRateCalibration
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativeCumulativeDelay
open Butterfly StationaryPacketHistory PacketJourneyTransport NativePacketJourney
variable {rate : NNReal} {p : unitInterval}
variable (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

/-- Retained original first-level arrivals on the current native prefix. -/
def source (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :=
  NativePacketMarginals.process k hr hp hp' hLoad n hn ⟨0, by omega⟩ root.1 root.2

/-- Elapsed time from the original external birth to the actual departure
at the end of the supplied FIFO prefix. -/
def packetMap (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool)
    (data : (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.Sample × LittleLaw.PacketMark) :
    LittleLaw.PacketMark :=
  (data.2.1, ((journey hr hp hp' hLoad n hn data.1 root data.2).2 - data.2.1).toNNReal)

theorem measurable_packetMap (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :
    Measurable (packetMap k hr hp hp' hLoad n hn root) :=
  (measurable_fst.comp measurable_snd).prodMk
    (((measurable_snd.comp (measurable_journey hr hp hp' hLoad n hn root)).sub
      (measurable_fst.comp measurable_snd)).real_toNNReal)

theorem packetMap_covariance (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool)
    (h : ℝ) (sample : (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.Sample)
    (packet : LittleLaw.PacketMark) :
    packetMap k hr hp hp' hLoad n hn root
      ((NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.input.timeShift h sample, MarkedCampbell.translate h packet) =
      StationaryMarkedTransport.translate h (packetMap k hr hp hp' hLoad n hn root (sample, packet)) := by
  have hJourney := journey_covariance hr hp hp' hLoad n hn root h sample packet
  have hTime := congrArg (fun position : Position (k + 1) => position.2) hJourney
  apply Prod.ext
  · rfl
  · change ((journey hr hp hp' hLoad n hn
        ((NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.input.timeShift h sample)
        root (MarkedCampbell.translate h packet)).2 - (h + packet.1)).toNNReal =
      ((journey hr hp hp' hLoad n hn sample root packet).2 - packet.1).toNNReal
    simp only [translatePosition] at hTime
    rw [hTime]
    apply congrArg Real.toNNReal
    ring

/-- Concrete stationary external-arrival Palm process of full physical
packet elapsed times. Its marks are constructed by following the packet. -/
def process (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :=
  StationaryPacketImage.toProcess (source k hr hp hp' hLoad n hn root)
    (packetMap k hr hp hp' hLoad n hn root) (measurable_packetMap k hr hp hp' hLoad n hn root)
    (fun h => (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.input.timeShift h)
    (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.input.preserving
    (fun h sample => (native hr hp hp' hLoad n hn).covariance h sample 0 root)
    (packetMap_covariance k hr hp hp' hLoad n hn root) (fun _ _ => rfl)

theorem process_events_ae (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :
    (process k hr hp hp' hLoad n hn root).events =ᵐ[
      (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure]
      (fun sample => ((native hr hp hp' hLoad n hn).events sample 0 root).map
        (fun packet => packetMap k hr hp hp' hLoad n hn root (sample, packet))) :=
  StationaryPacketImage.image_ae _ _ _

theorem process_rate (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :
    (process k hr hp hp' hLoad n hn root).rate =
      (RoutedPoissonSourceLaw.portRate rate p root.2 : ENNReal) := by
  have hPrefix := NativePacketMarginals.prefix_intensity (d := k + 1) hr hp hp' hLoad
    n k hn (by omega) (by omega) 0 (by omega) root
  calc
    _ = (source k hr hp hp' hLoad n hn root).rate := StationaryPacketImage.toProcess_rate _ _ _ _ _ _ _ _
    _ = (MeasureCampbell.native k hr hp hp' hLoad ⟨0, by omega⟩ root.1 root.2).rate :=
      congrArg (fun M : Measure LittleLaw.PacketMark => MarkedCampbell.unitMarks M Set.univ) hPrefix.symm
    _ = _ := NativeRateCalibration.native_rate k hr hp hp' hLoad _ _ _

theorem journey_ge_birth (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure,
      ∀ᵐ packet ∂(native hr hp hp' hLoad n hn).events sample 0 root,
        packet.1 ≤ (journey hr hp hp' hLoad n hn sample root packet).2 := by
  induction n with
  | zero =>
      exact Eventually.of_forall (fun sample => Eventually.of_forall (fun packet => by
        change packet.1 ≤ packet.1 + (packet.2 : ℝ)
        exact le_add_of_nonneg_right packet.2.coe_nonneg))
  | succ n ih =>
      let old := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin (k + 1) := ⟨n, by omega⟩
      have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae (ih (by omega))
      have hStep := journey_one_step_release (hr := hr) (hp := hp) (hp' := hp') (hLoad := hLoad) n hn root
      dsimp only at hStep
      filter_upwards [hOld, hStep] with sample hPrevious hRelease
      change (∀ᵐ packet ∂(native hr hp hp' hLoad n (by omega)).events
        (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) 0 root,
        packet.1 ≤ (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet).2) at hPrevious
      change (∀ᵐ packet ∂(native hr hp hp' hLoad (n + 1) hn).events sample 0 root,
        (journey hr hp hp' hLoad n (by omega)
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) root packet).2 + 1 ≤
        (journey hr hp hp' hLoad (n + 1) hn sample root packet).2) at hRelease
      have hRoot : (native hr hp hp' hLoad (n + 1) hn).events sample 0 root =
          (native hr hp hp' hLoad n (by omega)).events
            (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) 0 root := by
        change (if 0 = old.length then _ else _) = _
        rw [ite_eq_right (by rw [NativeFifoHistory.reference_length]; omega)]
      rw [hRoot] at hRelease ⊢
      filter_upwards [hPrevious, hRelease] with packet hBirth hDelay
      linarith

/-- The duration mark is almost surely the actual elapsed time, so its
Palm law describes physical packet delay and not a clipped proxy. -/
theorem physical_duration_ae (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure,
      ∀ᵐ packet ∂(native hr hp hp' hLoad n hn).events sample 0 root,
        ((packetMap k hr hp hp' hLoad n hn root (sample, packet)).2 : ℝ) =
          (journey hr hp hp' hLoad n hn sample root packet).2 - packet.1 := by
  filter_upwards [journey_ge_birth k hr hp hp' hLoad n hn root] with sample hSample
  filter_upwards [hSample] with packet hPacket
  exact Real.coe_toNNReal _ (sub_nonneg.mpr hPacket)
end ButterflyQueues.NativeCumulativeDelay