module
public import ButterflyQueues.AdaptiveRoutingLaw
public import ButterflyQueues.JointStationaryNetwork

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal

namespace ButterflyQueues.StationaryCouplingRouting
open Butterfly AdaptiveRoutingLaw SourceRoutingFactorization StationaryButterflyStep

theorem first_joint_law {ι E : Type*} [MeasurableSpace E]
    {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (history : (ι → BilateralRenewal.Gaps × ℝ) → E) (hHistory : Measurable history)
    (offset : (ι → BilateralRenewal.Gaps × ℝ) → ι → ℤ)
    (hOffset : ∀ v, Measurable (fun sources => offset sources v)) :
    MeasurePreserving
      (fun sources : ι → StationaryFirstLevel.Sample × ℝ =>
        observeNatural history offset
          ((fun i => (splitPhase (sources i)).1), fun i => (splitPhase (sources i)).2))
      (Measure.infinitePi (fun _ : ι => FirstLevelDepartureStreams.samplingLaw rate p))
      (((Measure.infinitePi (fun _ : ι => PoissonOriginCalibration.samplingLaw rate)).map history).prod
        (naturalRoutingLaw ι p)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact (observeNatural_preserving p history hHistory offset hOffset).comp
    (family_split_preserving ι hr p)

/-- The adaptive routing law on the actual nested next-layer sample space.
The observed history may include the external sources, all earlier routing
arrays, and all finite-start queues already constructed upstream. -/
theorem next_joint_law {d : ℕ} {rate : ℝ≥0} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (layer : JointStationaryNetwork.StatefulLayer d rate p) (stage : Fin d)
    {E : Type*} [MeasurableSpace E]
    (history : layer.base.Sample → E) (hHistory : Measurable history)
    (offset : layer.base.Sample → Address d → ℤ)
    (hOffset : ∀ v, Measurable (fun sample => offset sample v)) :
    MeasurePreserving
      (fun sample : (JointStationaryNetwork.next hr hp hp' hLoad layer stage).base.Sample =>
        observeNatural history offset sample.val)
      (JointStationaryNetwork.next hr hp hp' hLoad layer stage).base.measure
      ((layer.base.measure.map history).prod (naturalRoutingLaw (Address d) p)) := by
  have hFull := ae_good layer.base.input stage hr p hp hp' hLoad layer.base.rates
  exact observeNatural_good_preserving p history hHistory offset hOffset
    {pair | Good layer.base.input stage pair} (measurableSet_good layer.base.input stage) hFull

end ButterflyQueues.StationaryCouplingRouting
