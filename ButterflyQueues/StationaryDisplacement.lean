module
public import ButterflyQueues.Campbell

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Conservation of stationary event intensity under finite displacements

Replacing each arrival epoch by its departure epoch preserves intensity for
any stationary duration-marked process. Durations may be dependent and need
not have finite mean. This is an intensity theorem, not a Poisson-output law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ButterflyQueues.MarkedCampbell

def departureEpoch (event : Mark) : ℝ := event.1 + (event.2 : ℝ)

theorem measurable_departureEpoch : Measurable departureEpoch :=
  measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)

theorem volume_prod_departureEpoch (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    MeasurePreserving departureEpoch (volume.prod ν) volume := by
  have hShear : MeasurePreserving
      (fun p : ℝ≥0 × ℝ => (p.1, p.2 + (p.1 : ℝ))) (ν.prod volume) (ν.prod volume) := by
    simpa only [id_eq] using (MeasurePreserving.id ν).skew_product
      (μc := (volume : Measure ℝ)) (μd := volume)
      (g := fun (s : ℝ≥0) (t : ℝ) => t + (s : ℝ)) (by fun_prop)
      (Filter.Eventually.of_forall (fun s => (measurePreserving_add_right volume (s : ℝ)).map_eq))
  have h := (measurePreserving_snd (μ := ν) (ν := volume)).comp
    (hShear.comp (Measure.measurePreserving_swap (μ := volume) (ν := ν)))
  change MeasurePreserving departureEpoch (volume.prod ν) volume at h
  exact h

theorem StationaryPackets.departure_intensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (process : StationaryPackets Ω μ) :
    process.intensity.map departureEpoch = process.rate • volume := by
  have := process.palmDuration_probability
  rw [process.intensity_eq_rate_volume_palm, Measure.map_smul,
    (volume_prod_departureEpoch process.palmDuration).map_eq]
  exact measurable_departureEpoch.aemeasurable

theorem StationaryPackets.departure_intensity_finite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (process : StationaryPackets Ω μ) :
    IsFiniteMeasureOnCompacts (process.intensity.map departureEpoch) := by
  rw [process.departure_intensity]
  exact IsFiniteMeasureOnCompacts.smul volume process.rate_ne_top

end ButterflyQueues.MarkedCampbell
