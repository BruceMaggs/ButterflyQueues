module

public import ButterflyQueues.StationaryMarkedMeasure

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Campbell's formula from stationary marked packet laws

The duration Palm law is constructed by normalizing the expected duration-mark
counts in a unit interval. The formula follows from stationarity of the random
marked counting measure and finite expected time counts. Campbell's formula,
a Palm law, and independence of sojourn marks are not premises.

The data structure describes a stationary marked packet process. Its concrete
construction from the butterfly's queue dynamics remains a separate obligation
in the end-to-end network proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ButterflyQueues
namespace MarkedCampbell

/-- One real event contributes a Dirac measure; an absent label contributes zero. -/
noncomputable def eventMeasure : (Unit ⊕ Mark) → Measure Mark :=
  Sum.elim (fun _ => 0) Measure.dirac

/-- The marked counting measure of a packet record. -/
noncomputable def countingMeasure (packets : ℤ → (Unit ⊕ Mark)) : Measure Mark :=
  Measure.sum (fun label => eventMeasure (packets label))

/-- An individual marked-event measure is measurable. -/
theorem measurable_eventMeasure : Measurable eventMeasure := by
  exact measurable_const.sumElim Measure.measurable_dirac

/-- Measurable packet coordinates give a measurable random counting measure. -/
theorem measurable_countingMeasure {Ω : Type*} [MeasurableSpace Ω]
    (packets : Ω → ℤ → (Unit ⊕ Mark))
    (h : ∀ label, Measurable (fun ω => packets ω label)) :
    Measurable (fun ω => countingMeasure (packets ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simp only [countingMeasure, Measure.sum_apply _ hEvents]
  exact Measurable.tsum (fun label =>
    (Measure.measurable_coe hEvents).comp (measurable_eventMeasure.comp (h label)))

/-- Integrating against the counting measure is the actual sum over packets. -/
theorem lintegral_countingMeasure (packets : ℤ → (Unit ⊕ Mark))
    (observable : Mark → ℝ≥0∞) (h : Measurable observable) :
    (∫⁻ event, observable event ∂countingMeasure packets) =
      LittleLaw.packetSum observable packets := by
  rw [countingMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro label
  cases hPacket : packets label with
  | inl absent => simp [eventMeasure]
  | inr event => simp [eventMeasure, lintegral_dirac' _ h]

/-- Translating an event translates its point mass, and preserves absent labels. -/
theorem eventMeasure_translate (shift : ℝ) (event : Unit ⊕ Mark) :
    eventMeasure (Sum.map id (translate shift) event) =
      (eventMeasure event).map (translate shift) := by
  cases event with
  | inl absent => simp [eventMeasure]
  | inr packet => simp [eventMeasure, Measure.map_dirac' (measurable_translate shift)]

/-- Counting measures ignore label permutations, including the random
reindexing induced by translating a two-sided arrival stream. -/
theorem countingMeasure_translate_relabel (packets : ℤ → (Unit ⊕ Mark))
    (shift : ℝ) (relabel : ℤ ≃ ℤ) :
    countingMeasure (fun label => Sum.map id (translate shift) (packets (relabel label))) =
      (countingMeasure packets).map (translate shift) := by
  simp only [countingMeasure, eventMeasure_translate]
  rw [Measure.map_sum (measurable_translate shift).aemeasurable]
  exact Measure.sum_comp_equiv relabel (fun label =>
    (eventMeasure (packets label)).map (translate shift))

/-- A stationary marked packet process, specified without a Campbell identity.
Finite expected counts on compact time intervals are weaker than a full Poisson
law. The mark can depend on the entire queueing trajectory. -/
structure StationaryPackets (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  packets : Ω → ℤ → (Unit ⊕ Mark)
  measurable_packet : ∀ label, Measurable (fun ω => packets ω label)
  stationary : ∀ shift : ℝ, IdentDistrib
    (fun ω => (countingMeasure (packets ω)).map (translate shift))
    (fun ω => countingMeasure (packets ω)) μ μ
  finite_time_intensity : IsFiniteMeasureOnCompacts
    ((μ.bind (fun ω => countingMeasure (packets ω))).map Prod.fst)

namespace StationaryPackets

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Build the stationary marked-packet law from a measure-preserving time shift
and deterministic translation/relabeling of packet records. The duration mark
is unchanged by translation. This is the interface for a time-homogeneous
stationary queueing network, not a Campbell-formula hypothesis. -/
noncomputable def of_timeShift
    (packets : Ω → ℤ → (Unit ⊕ Mark))
    (hMeasurable : ∀ label, Measurable (fun ω => packets ω label))
    (shift : ℝ → Ω → Ω)
    (hPreserving : ∀ time, MeasurePreserving (shift time) μ μ)
    (relabel : ℝ → Ω → (ℤ ≃ ℤ))
    (hPacketShift : ∀ time ω label, packets (shift time ω) label =
      Sum.map id (translate time) (packets ω (relabel time ω label)))
    (hFinite : IsFiniteMeasureOnCompacts
      ((μ.bind (fun ω => countingMeasure (packets ω))).map Prod.fst)) :
    StationaryPackets Ω μ where
  packets := packets
  measurable_packet := hMeasurable
  finite_time_intensity := hFinite
  stationary := by
    intro time
    have hCounting := measurable_countingMeasure packets hMeasurable
    have hCovariant : ∀ ω, countingMeasure (packets (shift time ω)) =
        (countingMeasure (packets ω)).map (translate time) := by
      intro ω
      have hRecord : packets (shift time ω) =
          fun label => Sum.map id (translate time) (packets ω (relabel time ω label)) :=
        funext (hPacketShift time ω)
      rw [hRecord]
      exact countingMeasure_translate_relabel (packets ω) time (relabel time ω)
    refine ⟨((Measure.measurable_map _ (measurable_translate time)).comp hCounting).aemeasurable,
      hCounting.aemeasurable, ?_⟩
    calc
      _ = μ.map (fun ω => countingMeasure (packets (shift time ω))) := by
        congr 1
        funext ω
        exact (hCovariant ω).symm
      _ = (μ.map (shift time)).map (fun ω => countingMeasure (packets ω)) :=
        (Measure.map_map hCounting (hPreserving time).measurable).symm
      _ = _ := by rw [(hPreserving time).map_eq]

/-- Expected marked counting measure, constructed from the packet records. -/
noncomputable def intensity (process : StationaryPackets Ω μ) : Measure Mark :=
  μ.bind (fun ω => countingMeasure (process.packets ω))

/-- Expected sums are integrals against the constructed first-moment measure. -/
theorem expected_packetSum (process : StationaryPackets Ω μ)
    (observable : Mark → ℝ≥0∞) (h : Measurable observable) :
    (∫⁻ ω, LittleLaw.packetSum observable (process.packets ω) ∂μ) =
      ∫⁻ event, observable event ∂process.intensity := by
  rw [intensity, Measure.lintegral_bind
    (measurable_countingMeasure process.packets process.measurable_packet).aemeasurable
    h.aemeasurable]
  apply lintegral_congr
  intro ω
  exact (lintegral_countingMeasure (process.packets ω) observable h).symm

/-- Stationarity of packet laws gives translation invariance of the expected
marked measure, with no assumption about independent duration marks. -/
theorem intensity_stationary (process : StationaryPackets Ω μ) (shift : ℝ) :
    process.intensity.map (translate shift) = process.intensity := by
  rw [intensity, Measure.map_bind
    (measurable_countingMeasure process.packets process.measurable_packet).aemeasurable
    (measurable_translate shift).aemeasurable]
  exact congrArg Measure.join (process.stationary shift).map_eq

/-- Total arrival rate is expected marked-arrival mass in one unit interval. -/
noncomputable def rate (process : StationaryPackets Ω μ) : ℝ≥0∞ :=
  unitMarks process.intensity Set.univ

/-- The constructed rate is finite. -/
theorem rate_ne_top (process : StationaryPackets Ω μ) : process.rate ≠ ⊤ := by
  let : IsFiniteMeasureOnCompacts (process.intensity.map Prod.fst) :=
    process.finite_time_intensity
  let : IsFiniteMeasure (unitMarks process.intensity) := unitMarks_finite process.intensity
  exact measure_ne_top _ _

/-- Palm duration law from unit-window counts. At zero rate choose duration
zero; the Campbell identity then still holds with zero intensity. -/
noncomputable def palmDuration (process : StationaryPackets Ω μ) : Measure ℝ≥0 := by
  classical
  exact if process.rate = 0 then Measure.dirac 0 else
    process.rate⁻¹ • unitMarks process.intensity

/-- The constructed Palm duration law is a probability, including the
conventional zero-rate branch. -/
theorem palmDuration_probability (process : StationaryPackets Ω μ) :
    IsProbabilityMeasure process.palmDuration := by
  classical
  by_cases hZero : process.rate = 0
  · simp only [palmDuration, ite_eq_left hZero]
    infer_instance
  · constructor
    simp only [palmDuration, ite_eq_right hZero, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZero process.rate_ne_top

/-- Normalization loses no information, even when the arrival rate is zero. -/
theorem unitMarks_eq_rate_smul_palm (process : StationaryPackets Ω μ) :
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
theorem intensity_eq_rate_volume_palm (process : StationaryPackets Ω μ) :
    process.intensity = process.rate • (volume.prod process.palmDuration) := by
  let : IsFiniteMeasureOnCompacts (process.intensity.map Prod.fst) :=
    process.finite_time_intensity
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [eq_volume_prod_unitMarks process.intensity process.intensity_stationary,
    process.unitMarks_eq_rate_smul_palm, Measure.prod_smul_right]

/-- Campbell's formula for arbitrary measurable nonnegative observables.
Only stationarity and finite time intensity are assumed. The Palm law is
constructed and need not be independent of any arrival or routing history. -/
theorem campbell (process : StationaryPackets Ω μ)
    (observable : Mark → ℝ≥0∞) (h : Measurable observable) :
    (∫⁻ ω, LittleLaw.packetSum observable (process.packets ω) ∂μ) =
      process.rate * ∫⁻ arrival : ℝ, ∫⁻ duration : ℝ≥0,
        observable (arrival, duration) ∂process.palmDuration := by
  let : IsProbabilityMeasure process.palmDuration := process.palmDuration_probability
  rw [process.expected_packetSum observable h, process.intensity_eq_rate_volume_palm,
    lintegral_smul_measure, lintegral_prod _ h.aemeasurable]
  rfl

/-- Package the proved Campbell theorem for the existing Little-law interface. -/
noncomputable def toCampbellArrivals (process : StationaryPackets Ω μ) :
    LittleLaw.CampbellArrivals Ω μ where
  packets := process.packets
  measurable_packet := process.measurable_packet
  rate := process.rate
  durationLaw := process.palmDuration
  durationLaw_probability := process.palmDuration_probability
  campbell := process.campbell
/-- The rate is the expected number of all packet arrivals in a unit interval. -/
theorem rate_eq_expected_unitCount (process : StationaryPackets Ω μ) :
    process.rate = ∫⁻ ω, countingMeasure (process.packets ω)
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ∂μ := by
  rw [rate, unitMarks_apply _ _ MeasurableSet.univ, intensity,
    Measure.bind_apply (measurableSet_Ioc.prod MeasurableSet.univ)
      (measurable_countingMeasure process.packets process.measurable_packet).aemeasurable]

/-- The Palm duration law has exactly the unit-window count interpretation
used in the mathematical proof: expected marked count divided by arrival rate. -/
theorem palmDuration_apply (process : StationaryPackets Ω μ) (hPositive : process.rate ≠ 0)
    (durations : Set ℝ≥0) (hDurations : MeasurableSet durations) :
    process.palmDuration durations = process.rate⁻¹ *
      ∫⁻ ω, countingMeasure (process.packets ω) (Set.Ioc (0 : ℝ) 1 ×ˢ durations) ∂μ := by
  classical
  rw [palmDuration, ite_eq_right hPositive, smul_apply, unitMarks_apply _ _ hDurations,
    intensity, Measure.bind_apply (measurableSet_Ioc.prod hDurations)
      (measurable_countingMeasure process.packets process.measurable_packet).aemeasurable]
  rfl

/-- The arrival-average mean sojourn duration under the constructed Palm law. -/
noncomputable def meanDelay (process : StationaryPackets Ω μ) : ℝ≥0∞ :=
  process.toCampbellArrivals.meanDelay

/-- Little's law for a stationary marked packet process, with Campbell's
formula now a proved theorem rather than a field supplied by the application. -/
theorem little_law (process : StationaryPackets Ω μ) :
    (∫⁻ ω, LittleLaw.packetSum LittleLaw.presentAtZero (process.packets ω) ∂μ) =
      process.rate * process.meanDelay := by
  exact process.toCampbellArrivals.little_law

end StationaryPackets
end MarkedCampbell
namespace Butterfly.StationaryConversionLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {dimension : ℕ} {hDimension : 0 < dimension}
variable {family : Butterfly.EmptyStartConversionFamily Ω dimension hDimension}
variable {cut : Fin dimension}

/-- Use the proved Campbell theorem for stationary FIFO and mixed marked packet
processes. The application supplies their stationary laws, finite time
intensities, and equality with actual cut populations, not Campbell identities.
Constructing these stationary packet records from butterfly dynamics remains
an explicit end-to-end obligation. -/
theorem meanDelay_le_of_stationaryPackets
    (limit : Butterfly.StationaryConversionLimit μ family cut)
    (fifo mixed : MarkedCampbell.StationaryPackets Ω μ)
    (hRate : fifo.rate = mixed.rate)
    (hPositive : fifo.rate ≠ 0) (hFinite : fifo.rate ≠ ⊤)
    (hFIFOAccounting : ∀ᵐ ω ∂μ, limit.fifo.value 0 ω =
      LittleLaw.packetSum LittleLaw.presentAtZero (fifo.packets ω))
    (hMixedAccounting : ∀ᵐ ω ∂μ, limit.mixed.value 0 ω =
      LittleLaw.packetSum LittleLaw.presentAtZero (mixed.packets ω)) :
    fifo.meanDelay ≤ mixed.meanDelay := by
  exact limit.meanDelay_le_of_campbell fifo.toCampbellArrivals mixed.toCampbellArrivals
    hRate hPositive hFinite hFIFOAccounting hMixedAccounting

end Butterfly.StationaryConversionLimit
end ButterflyQueues
