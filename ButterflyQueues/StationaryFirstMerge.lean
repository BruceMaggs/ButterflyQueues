module
public import ButterflyQueues.StationaryFirstLevel
public import ButterflyQueues.Butterfly
public import ButterflyQueues.StationarySources

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal

namespace ButterflyQueues.StationaryFirstMerge
open Butterfly

abbrev Configuration (dimension : ℕ) := Address dimension → StationaryFirstLevel.Snapshot

noncomputable def law (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) :
    Measure (Configuration dimension) :=
  Measure.infinitePi (fun _ => StationaryFirstLevel.law rate p)

theorem law_probability (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (law dimension rate p) := by
  have := StationaryFirstLevel.law_probability hr p
  unfold law
  infer_instance

noncomputable def moveOrigin {dimension : ℕ} (h : ℝ) (configuration : Configuration dimension) :
    Configuration dimension :=
  fun address => StationaryFirstLevel.moveOrigin h (configuration address)

theorem measurable_moveOrigin (dimension : ℕ) (h : ℝ) :
    Measurable (@moveOrigin dimension h) :=
  measurable_pi_iff.mpr (fun address =>
    (StationaryFirstLevel.measurable_moveOrigin h).comp (measurable_pi_apply address))

theorem moveOrigin_preserving (dimension : ℕ) {rate : ℝ≥0} (hr : 0 < rate)
    (p : unitInterval) (h : ℝ) :
    MeasurePreserving (@moveOrigin dimension h) (law dimension rate p) (law dimension rate p) := by
  have := StationaryFirstLevel.law_probability hr p
  refine ⟨measurable_moveOrigin dimension h, ?_⟩
  change (Measure.infinitePi (fun _ : Address dimension => StationaryFirstLevel.law rate p)).map
    (fun configuration address => StationaryFirstLevel.moveOrigin h (configuration address)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => StationaryFirstLevel.measurable_moveOrigin h)]
  simp_rw [StationaryFirstLevel.law_stationary hr p h]
  rfl

noncomputable def departures {dimension : ℕ} (configuration : Configuration dimension)
    (address : Address dimension) (port : Bool) : Measure ℝ :=
  (configuration address port).map MarkedCampbell.departureEpoch

theorem measurable_departures (dimension : ℕ) (address : Address dimension) (port : Bool) :
    Measurable (fun configuration : Configuration dimension =>
      departures configuration address port) :=
  (Measure.measurable_map _ MarkedCampbell.measurable_departureEpoch).comp
    ((measurable_pi_apply port).comp (measurable_pi_apply address))

theorem departures_covariance {dimension : ℕ} (configuration : Configuration dimension)
    (address : Address dimension) (port : Bool) (h : ℝ) :
    departures (moveOrigin h configuration) address port =
      (departures configuration address port).map (fun t => t - h) := by
  unfold departures moveOrigin StationaryFirstLevel.moveOrigin
  have hMap : Measurable (fun t : ℝ => t - h) := measurable_id.sub measurable_const
  rw [Measure.map_map MarkedCampbell.measurable_departureEpoch
      (MarkedCampbell.measurable_translate (-h)),
    Measure.map_map hMap MarkedCampbell.measurable_departureEpoch]
  congr 1
  funext event
  simp [MarkedCampbell.departureEpoch, MarkedCampbell.translate]
  ring

/-- Both incoming ports, with multiplicities retained. -/
noncomputable def arrivals {dimension : ℕ} (stage : Fin dimension)
    (configuration : Configuration dimension) (address : Address dimension) : Measure ℝ :=
  departures configuration address false + departures configuration (flipBit stage address) true

theorem measurable_arrivals (dimension : ℕ) (stage : Fin dimension) :
    Measurable (fun configuration : Configuration dimension => arrivals stage configuration) :=
  measurable_pi_iff.mpr (fun address =>
    (measurable_departures dimension address false).add
      (measurable_departures dimension (flipBit stage address) true))

theorem arrivals_covariance {dimension : ℕ} (stage : Fin dimension)
    (configuration : Configuration dimension) (address : Address dimension) (h : ℝ) :
    arrivals stage (moveOrigin h configuration) address =
      (arrivals stage configuration address).map (fun t => t - h) := by
  unfold arrivals
  have hMap : Measurable (fun t : ℝ => t - h) := measurable_id.sub measurable_const
  rw [departures_covariance, departures_covariance,
    Measure.map_add _ _ hMap]

/-- Joint stationarity of all actual merged inputs to the second service level. -/
theorem arrivals_stationary {dimension : ℕ} (stage : Fin dimension) {rate : ℝ≥0}
    (hr : 0 < rate) (p : unitInterval) (h : ℝ) :
    IdentDistrib
      (fun configuration : Configuration dimension => fun address =>
        (arrivals stage configuration address).map (fun t => t - h))
      (arrivals stage) (law dimension rate p) (law dimension rate p) := by
  have hShift := moveOrigin_preserving dimension hr p h
  have hLaw : IdentDistrib (@moveOrigin dimension h) id
      (law dimension rate p) (law dimension rate p) :=
    ⟨hShift.measurable.aemeasurable, measurable_id.aemeasurable,
      by rw [hShift.map_eq, Measure.map_id]⟩
  have hResult := hLaw.comp (measurable_arrivals dimension stage)
  have hFunction : (arrivals stage ∘ moveOrigin h) =
      (fun configuration : Configuration dimension => fun address =>
        (arrivals stage configuration address).map (fun t => t - h)) := by
    funext configuration address
    exact arrivals_covariance stage configuration address h
  rw [hFunction] at hResult
  exact hResult

end ButterflyQueues.StationaryFirstMerge
