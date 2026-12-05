module
public import ButterflyQueues.NativePacketMarginals
public import ButterflyQueues.PacketFlowBalance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.NativePacketOutputs
open Butterfly StationaryPacketHistory
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem first_configuration_points (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (s : Set ℝ) (hs : MeasurableSet s) :
    ∀ᵐ cfg ∂StationaryFirstMerge.law d rate p, ∀ v port,
      (CanonicalDeparture.points (ConcreteInitialLayer.encode cfg v port)) s = StationaryFirstMerge.departures cfg v port s := by
  rw [ae_all_iff]
  intro v
  rw [ae_all_iff]
  intro port
  have hm : Measurable (fun cfg : StationaryFirstMerge.Configuration d =>
      CanonicalDeparture.points (ConcreteInitialLayer.encode cfg v port)) :=
    CanonicalDeparture.measurable_points _ (fun i =>
      (measurable_pi_apply i).comp ((measurable_pi_apply port).comp
        ((measurable_pi_apply v).comp (ConcreteInitialLayer.measurable_encode d))))
  have hSet := measurableSet_eq_fun ((Measure.measurable_coe hs).comp hm)
    ((Measure.measurable_coe hs).comp (StationaryFirstMerge.measurable_departures d v port))
  rw [← BilateralButterflyConstruction.sourceLaw_map_configuration d hr p]
  apply (ae_map_iff (BilateralButterflyConstruction.measurable_configuration d).aemeasurable hSet).mpr
  filter_upwards [ConcreteInitialLayer.ae_source_properties d hr p hp hp' hLoad] with sources hSources
  exact congrArg (fun M : Measure ℝ => M s) (hSources.2.2 v port)

theorem first_output_identity (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (s : Set ℝ) (hs : MeasurableSet s) :
    ∀ᵐ sample ∂RetainedInitialLayer.law d rate p, ∀ v port,
      TwoSidedMerge.countingMeasure ((RetainedInitialLayer.input d hr p hp hp' hLoad).output sample v port) s =
        (sample.val.1 v port).map MarkedCampbell.departureEpoch s := by
  have hEncoded : ∀ᵐ raw ∂RetainedInitialLayer.rawLaw d rate p,
      raw.2 = ConcreteInitialLayer.encode raw.1 := by
    have hSet : MeasurableSet {raw : RetainedInitialLayer.Raw d | raw.2 = ConcreteInitialLayer.encode raw.1} :=
      measurableSet_eq_fun measurable_snd ((ConcreteInitialLayer.measurable_encode d).comp measurable_fst)
    rw [RetainedInitialLayer.rawLaw]
    apply (ae_map_iff (RetainedInitialLayer.measurable_encode d).aemeasurable hSet).mpr
    exact Eventually.of_forall (fun _ => rfl)
  have hInclude := FullMeasureSubtype.inclusion_preserving (RetainedInitialLayer.measurableSet_good d)
    (RetainedInitialLayer.ae_good d hr p hp hp' hLoad)
  have hFirst := (RetainedInitialLayer.configuration_preserving d hr p hp hp' hLoad).quasiMeasurePreserving.ae
    (first_configuration_points (d := d) hr hp hp' hLoad s hs)
  filter_upwards [hInclude.quasiMeasurePreserving.ae hEncoded, hFirst] with sample hSample hPoints
  intro v port
  change (CanonicalDeparture.points (sample.val.2 v port)) s = StationaryFirstMerge.departures sample.val.1 v port s
  rw [hSample]
  exact hPoints v port

/-- The actual routed FIFO output enumeration represents the departure
measure of the retained local packet records on the original full-measure law. -/
theorem next_output_identity (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : StationaryLayerClosure.Layer d rate p) (stage : Fin d) :
    ∀ᵐ pair ∂StationaryButterflyStep.goodLaw old.input stage p, ∀ v port,
      TwoSidedMerge.countingMeasure (StationaryButterflyStep.regularOutput old.input stage pair v port) =
        (StationaryButterflyStep.snapshot old.input stage pair.val v port).map MarkedCampbell.departureEpoch := by
  have hFull := StationaryButterflyStep.ae_good old.input stage hr p hp hp' hLoad old.rates
  have hInclude := FullMeasureSubtype.inclusion_preserving
    (StationaryButterflyStep.measurableSet_good old.input stage) hFull
  have hDrift := hInclude.quasiMeasurePreserving.ae
    (StationaryButterflyStep.backward_drift_of_output_rates old.input stage hr p hp hp' hLoad old.rates)
  filter_upwards [hDrift] with pair hPair
  intro v port
  exact StationaryButterflyStep.countingMeasure_indexedOutput old.input stage pair.val v port
    (pair.property v port).1 (hPair v port)

/-- Last-level physical departures of every native FIFO prefix retain
exactly the existing stationary layer's regular output streams. -/
theorem native_last_output_identity (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n < d) (s : Set ℝ) (hs : MeasurableSet s) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.measure,
      ∀ v port,
      TwoSidedMerge.countingMeasure ((NativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.input.output sample v port) s =
        ((native hr hp hp' hLoad n hn).events sample n (v, port)).map MarkedCampbell.departureEpoch s := by
  cases n with
  | zero => exact first_output_identity hr hp hp' hLoad s hs
  | succ n =>
      let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin d := ⟨n, by omega⟩
      filter_upwards [next_output_identity hr hp hp' hLoad old.base stage] with sample hSample
      intro v port
      change TwoSidedMerge.countingMeasure (StationaryButterflyStep.regularOutput old.base.input stage sample v port) s =
        (if n + 1 = old.length then StationaryButterflyStep.snapshot old.base.input stage sample.val v port
          else (native hr hp hp' hLoad n (by omega)).events
            (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) (n + 1) (v, port)).map _ s
      have hLength : old.length = n + 1 := NativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)
      rw [ite_eq_left hLength.symm]
      exact congrArg (fun M : Measure ℝ => M s) (hSample v port)
end ButterflyQueues.NativePacketOutputs