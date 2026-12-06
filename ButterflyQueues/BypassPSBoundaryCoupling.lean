module
public import ButterflyQueues.PoissonClockDecoder
public import ButterflyQueues.BypassPSLayer
public import ButterflyQueues.PSStationaryTails
public import ButterflyQueues.PoissonFutureRate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.InstantaneousPaths

theorem arrivals_eq_departures_ae {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ path ∂law rate, LCFSCycles.arrivalProcess path = LCFSCycles.departureProcess path := by
  have hc : ∀ᵐ path ∂law rate,
      RealRationalCounts.encode (LCFSCycles.arrivalProcess path) =
        RealRationalCounts.encode (LCFSCycles.departureProcess path) := by
    rw [law]
    apply (ae_map_iff measurable_path.aemeasurable
      (measurableSet_eq_fun (RealRationalCounts.measurable_encode.comp LCFSCycles.measurable_arrivalProcess)
        (RealRationalCounts.measurable_encode.comp LCFSCycles.measurable_departureProcess))).mpr
    exact Eventually.of_forall (fun events => by
      dsimp only [Function.comp_apply]
      rw [arrivals_path, departures_path])
  have hl := (input_preserving rate).quasiMeasurePreserving.ae (EquilibriumExponential.sourceLaw_ae_locallyFinite hr)
  filter_upwards [hc, hl] with path hp hLocal
  exact OrderedPointRecovery.eq_of_locallyFinite_encode_eq _ _ hLocal hp

end ButterflyQueues.InstantaneousPaths

namespace ButterflyQueues.BypassPSBoundaryCoupling
open Butterfly RoutedPoissonSourceLaw BypassFiniteStationaryCoupling
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

def projection (sample : BypassPSLayer.Sample (Address d)) : BypassPoissonBoundary.Sample d :=
  fun index => PoissonClockFlow.decode (LCFSCycles.departureProcess (sample index))

theorem projection_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) :
    MeasurePreserving (@projection d) (BypassPSLayer.law (Address d) rate p)
      (BypassPoissonBoundary.law d rate p) :=
  (PoissonClockFlow.family_decode_preserving (fun index : Address d × Bool => portRate rate p index.2)
    (fun index => BypassPoissonBoundary.port_positive hr hp hp' index.2)).comp
      (show MeasurePreserving (BypassPSLayer.outputs (Address d)) (BypassPSLayer.law (Address d) rate p)
        (Measure.infinitePi (fun index : Address d × Bool => EquilibriumExponential.sourceLaw (portRate rate p index.2))) from
        ⟨BypassPSLayer.measurable_outputs _, BypassPSLayer.output_joint_law _ rate p hLoad⟩)

def finiteOutput (sample : BypassPSLayer.Sample (Address d)) (v : Address d) (port : Bool) : ℕ → ℝ :=
  if port then PSStationaryTails.replay (sample (v, true))
  else PoissonFutureStream.stream (LCFSCycles.arrivalProcess (sample (v, false)))

theorem measurable_finiteOutput (v : Address d) (port : Bool) (n : ℕ) :
    Measurable (fun sample => finiteOutput sample v port n) := by
  cases port
  · exact ((PoissonFutureStream.measurable_stream n).comp LCFSCycles.measurable_arrivalProcess).comp
      (measurable_pi_apply (v, false))
  · exact (PSStationaryTails.measurable_replay n).comp (measurable_pi_apply (v, true))

def source (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : Construction d rate p where
  reference := BypassJointStationaryNetwork.source (BypassPoissonBoundary.layer d hr hp hp')
  Sample := BypassPSLayer.Sample (Address d)
  measure := BypassPSLayer.law (Address d) rate p
  probability := BypassPSLayer.law_probability _ rate p hLoad
  projection := projection
  projection_preserving := projection_preserving hr hp hp' hLoad
  Noise := BypassPSLayer.Sample (Address d)
  noiseLaw := BypassPSLayer.law (Address d) rate p
  noise_probability := BypassPSLayer.law_probability _ rate p hLoad
  noise := id
  noise_preserving := MeasurePreserving.id _
  output := finiteOutput
  measurable_output := measurable_finiteOutput
  ordered_output := Eventually.of_forall (fun sample v port => by
    cases port
    · exact PoissonFutureStream.monotone _
    · exact PSStationaryTails.monotone_replay _)
  state _ _ _ _ := 0
  measurable_state _ _ _ := measurable_const

theorem source_matches (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) : Matches (source (d := d) hr hp hp' hLoad) := by
  have : ∀ index : Address d × Bool, IsProbabilityMeasure (BypassPSLayer.portLaw rate p index.2) :=
    fun index => BypassPSLayer.portLaw_probability rate p hLoad index.2
  have hCoord (index : Address d × Bool) : MeasurePreserving (fun sample : BypassPSLayer.Sample (Address d) => sample index)
      (BypassPSLayer.law (Address d) rate p) (BypassPSLayer.portLaw rate p index.2) :=
    measurePreserving_eval_infinitePi _ index
  have hOut (index : Address d × Bool) := (BypassPSLayer.output_preserving rate p hLoad index.2).comp (hCoord index)
  have hIn (index : Address d × Bool) := (BypassPSLayer.input_preserving rate p hLoad index.2).comp (hCoord index)
  have hReference : ∀ᵐ sample ∂BypassPSLayer.law (Address d) rate p, ∀ index : Address d × Bool,
      RoutedQueueRestriction.positive
        (PoissonClockFlow.stream (projection sample index).val (projection sample index).property) =
          PoissonFutureStream.stream (LCFSCycles.departureProcess (sample index)) := by
    rw [ae_all_iff]
    intro index
    exact (hOut index).quasiMeasurePreserving.ae
      (PoissonClockFlow.positive_decode_ae (BypassPoissonBoundary.port_positive hr hp hp' index.2))
  have hInputMean : ∀ᵐ sample ∂BypassPSLayer.law (Address d) rate p, ∀ index : Address d × Bool,
      Tendsto (fun n : ℕ => PoissonFutureStream.stream (LCFSCycles.arrivalProcess (sample index)) n / (n : ℝ))
        atTop (𝓝 (portRate rate p index.2 : ℝ)⁻¹) := by
    rw [ae_all_iff]
    intro index
    exact (hIn index).quasiMeasurePreserving.ae
      (PoissonFutureRate.ae_average (BypassPoissonBoundary.port_positive hr hp hp' index.2))
  have hOutputMean : ∀ᵐ sample ∂BypassPSLayer.law (Address d) rate p, ∀ index : Address d × Bool,
      Tendsto (fun n : ℕ => PoissonFutureStream.stream (LCFSCycles.departureProcess (sample index)) n / (n : ℝ))
        atTop (𝓝 (portRate rate p index.2 : ℝ)⁻¹) := by
    rw [ae_all_iff]
    intro index
    exact (hOut index).quasiMeasurePreserving.ae
      (PoissonFutureRate.ae_average (BypassPoissonBoundary.port_positive hr hp hp' index.2))
  have hInstant : ∀ᵐ sample ∂BypassPSLayer.law (Address d) rate p, ∀ v : Address d,
      LCFSCycles.arrivalProcess (sample (v, false)) = LCFSCycles.departureProcess (sample (v, false)) := by
    rw [ae_all_iff]
    intro v
    exact (hCoord (v, false)).quasiMeasurePreserving.ae
      (InstantaneousPaths.arrivals_eq_departures_ae (BypassPoissonBoundary.port_positive hr hp hp' false))
  filter_upwards [hReference, hInputMean, hOutputMean, hInstant] with sample href hin hout hz
  refine ⟨?_, ?_, Eventually.of_forall (fun _ => rfl)⟩
  · intro v port
    cases port
    · change TailCoupling.Equivalent (PoissonFutureStream.stream (LCFSCycles.arrivalProcess (sample (v, false))))
        (RoutedQueueRestriction.positive (PoissonClockFlow.stream (projection sample (v, false)).val
          (projection sample (v, false)).property))
      rw [hz v]
      rw [href (v, false)]
      exact TailCoupling.equivalent_refl _
    · change TailCoupling.Equivalent (PSStationaryTails.replay (sample (v, true)))
        (RoutedQueueRestriction.positive (PoissonClockFlow.stream (projection sample (v, true)).val
          (projection sample (v, true)).property))
      rw [href (v, true)]
      exact PSStationaryTails.equivalent_output _
  · intro v port
    have he : (portRate rate p port : ℝ) = (rate : ℝ) * QueueInput.portProbability p port :=
      PoissonColourCounts.routing_rate _ _ _
    cases port
    · change Tendsto (fun n : ℕ => PoissonFutureStream.stream (LCFSCycles.arrivalProcess (sample (v, false))) n / (n : ℝ)) _ _
      simpa only [he, mul_inv_rev, mul_comm] using hin (v, false)
    · have hh := BilateralRates.average_add _ _ (hout (v, true)) (PSStationaryTails.initial (sample (v, true)))
      change Tendsto (fun n : ℕ => PSStationaryTails.replay (sample (v, true)) n / (n : ℝ)) _ _
      simpa only [he, mul_inv_rev, mul_comm, PSStationaryTails.replay, PSStationaryTails.output, Nat.add_comm] using hh

end ButterflyQueues.BypassPSBoundaryCoupling
