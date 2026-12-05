module
public import ButterflyQueues.StationaryPacketService
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.MeasureCampbell
open MarkedCampbell

/-- A stationary random marked measure, allowing the actual retained
packet measures without introducing an artificial packet enumeration. -/
structure Process (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  events : Ω → Measure LittleLaw.PacketMark
  measurable_events : Measurable events
  stationary : ∀ h, IdentDistrib (fun sample => (events sample).map (translate h)) events μ μ
  finite_time_intensity : IsFiniteMeasureOnCompacts ((μ.bind events).map Prod.fst)

namespace Process
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def intensity (process : Process Ω μ) : Measure LittleLaw.PacketMark := μ.bind process.events

theorem expected_integral (process : Process Ω μ) (observable : Mark → ENNReal) (h : Measurable observable) :
    (∫⁻ sample, ∫⁻ event, observable event ∂process.events sample ∂μ) =
      ∫⁻ event, observable event ∂process.intensity :=
  (Measure.lintegral_bind process.measurable_events.aemeasurable h.aemeasurable).symm

theorem intensity_stationary (process : Process Ω μ) (h : ℝ) :
    process.intensity.map (translate h) = process.intensity := by
  rw [intensity, Measure.map_bind process.measurable_events.aemeasurable (measurable_translate h).aemeasurable]
  exact congrArg Measure.join (process.stationary h).map_eq
/-- Total arrival rate is expected marked-arrival mass in one unit interval. -/
noncomputable def rate (process : Process Ω μ) : ℝ≥0∞ :=
  unitMarks process.intensity Set.univ

/-- The constructed rate is finite. -/
theorem rate_ne_top (process : Process Ω μ) : process.rate ≠ ⊤ := by
  let : IsFiniteMeasureOnCompacts (process.intensity.map Prod.fst) :=
    process.finite_time_intensity
  let : IsFiniteMeasure (unitMarks process.intensity) := unitMarks_finite process.intensity
  exact measure_ne_top _ _

/-- Palm duration law from unit-window counts. At zero rate choose duration
zero; the Campbell identity then still holds with zero intensity. -/
noncomputable def palmDuration (process : Process Ω μ) : Measure ℝ≥0 := by
  classical
  exact if process.rate = 0 then Measure.dirac 0 else
    process.rate⁻¹ • unitMarks process.intensity

/-- The constructed Palm duration law is a probability, including the
conventional zero-rate branch. -/
theorem palmDuration_probability (process : Process Ω μ) :
    IsProbabilityMeasure process.palmDuration := by
  classical
  by_cases hZero : process.rate = 0
  · simp only [palmDuration, ite_eq_left hZero]
    infer_instance
  · constructor
    simp only [palmDuration, ite_eq_right hZero, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZero process.rate_ne_top

/-- Normalization loses no information, even when the arrival rate is zero. -/
theorem unitMarks_eq_rate_smul_palm (process : Process Ω μ) :
    unitMarks process.intensity = process.rate • process.palmDuration := by
  classical
  by_cases hZero : process.rate = 0
  · have hMeasure : unitMarks process.intensity = 0 := Measure.measure_univ_eq_zero.mp hZero
    rw [hZero, zero_smul]
    exact hMeasure
  · rw [palmDuration, ite_eq_right hZero, smul_smul,
      ENNReal.mul_inv_cancel hZero process.rate_ne_top, one_smul]

/-- The marked first-moment measure factors into time, arrival rate, and the
constructed Palm law. This is proved, not included in the process specification. -/
theorem intensity_eq_rate_volume_palm (process : Process Ω μ) :
    process.intensity = process.rate • (volume.prod process.palmDuration) := by
  let : IsFiniteMeasureOnCompacts (process.intensity.map Prod.fst) :=
    process.finite_time_intensity
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [eq_volume_prod_unitMarks process.intensity process.intensity_stationary,
    process.unitMarks_eq_rate_smul_palm, Measure.prod_smul_right]

/-- Campbell's formula for arbitrary measurable nonnegative observables.
Only stationarity and finite time intensity are assumed. The Palm law is
constructed and need not be independent of any arrival or routing history. -/
theorem campbell (process : Process Ω μ)
    (observable : Mark → ℝ≥0∞) (h : Measurable observable) :
    (∫⁻ ω, (∫⁻ event, observable event ∂process.events ω) ∂μ) =
      process.rate * ∫⁻ arrival : ℝ, ∫⁻ duration : ℝ≥0,
        observable (arrival, duration) ∂process.palmDuration := by
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [process.expected_integral observable h, process.intensity_eq_rate_volume_palm,
    lintegral_smul_measure, lintegral_prod _ h.aemeasurable]
  rfl

def meanDelay (process : Process Ω μ) : ENNReal :=
  ∫⁻ duration : NNReal, (duration : ENNReal) ∂process.palmDuration

/-- Little's law for the actual marked packet population. The Palm law
is constructed from unit-window arrival counts, rather than assumed. -/
theorem little_law (process : Process Ω μ) :
    (∫⁻ sample, StationaryPacketHistory.population (process.events sample) 0 ∂μ) =
      process.rate * process.meanDelay := by
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  calc
    _ = ∫⁻ sample, ∫⁻ packet, LittleLaw.presentAtZero packet ∂process.events sample ∂μ := by
      apply lintegral_congr
      intro sample
      exact lintegral_congr (fun packet => (LittleLaw.presentAtZero_eq_presentAt packet).symm)
    _ = process.rate * ∫⁻ arrival : ℝ, ∫⁻ duration : NNReal,
        LittleLaw.presentAtZero (arrival, duration) ∂process.palmDuration :=
      process.campbell LittleLaw.presentAtZero LittleLaw.measurable_presentAtZero
    _ = process.rate * ∫⁻ duration : NNReal, (∫⁻ arrival : ℝ,
        LittleLaw.presentAtZero (arrival, duration)) ∂process.palmDuration := by
      congr 1
      exact lintegral_lintegral_swap LittleLaw.measurable_presentAtZero.aemeasurable
    _ = _ := by simp only [LittleLaw.lintegral_presentAtZero, meanDelay]

theorem rate_eq_expected_unitCount (process : Process Ω μ) :
    process.rate = ∫⁻ sample, process.events sample (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ∂μ := by
  rw [rate, unitMarks_apply _ _ MeasurableSet.univ, intensity,
    Measure.bind_apply (measurableSet_Ioc.prod MeasurableSet.univ) process.measurable_events.aemeasurable]

theorem palmDuration_apply (process : Process Ω μ) (hPositive : process.rate ≠ 0)
    (durations : Set NNReal) (hDurations : MeasurableSet durations) :
    process.palmDuration durations = process.rate⁻¹ *
      ∫⁻ sample, process.events sample (Set.Ioc (0 : ℝ) 1 ×ˢ durations) ∂μ := by
  classical
  rw [palmDuration, ite_eq_right hPositive, smul_apply, unitMarks_apply _ _ hDurations,
    intensity, Measure.bind_apply (measurableSet_Ioc.prod hDurations) process.measurable_events.aemeasurable]
  rfl
end Process

open Butterfly StationaryPacketHistory
variable {rate : NNReal} {p : unitInterval}

/-- The concrete stationary FIFO queue Palm process on the original
constructed network sample space. Every structural premise is supplied. -/
def native (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) :
    Process (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.Sample
      (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.measure where
  events sample := (StationaryPacketHistory.native hr hp hp' hLoad k (by omega)).events sample j.val (v, port)
  measurable_events := (StationaryPacketHistory.native hr hp hp' hLoad k (by omega)).measurable_events j.val (v, port)
  stationary h := (StationaryPacketHistory.native hr hp hp' hLoad k (by omega)).events_stationary _ j.val (v, port) h
  finite_time_intensity := StationaryPacketService.native_finite_time k hr hp hp' hLoad j v port

/-- Physical stationary Little's identity for every actual interior FIFO
butterfly output queue. There are no Campbell, Palm-law, count-accounting,
or finite-intensity premises. -/
theorem native_little_law (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) :
    (∫⁻ sample, FifoPopulationAccounting.countOfWork
      ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample j.val (v, port))
      ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.measure) =
      (native k hr hp hp' hLoad j v port).rate * (native k hr hp hp' hLoad j v port).meanDelay := by
  rw [← Process.little_law]
  apply lintegral_congr_ae
  filter_upwards [(StationaryPacketHistory.native (d := k + 1) hr hp hp' hLoad k (by omega)).accounting 0]
    with sample hSample
  exact (hSample j.val (by rw [NativeFifoHistory.reference_length]; exact j.isLt) (v, port)).symm
end ButterflyQueues.MeasureCampbell