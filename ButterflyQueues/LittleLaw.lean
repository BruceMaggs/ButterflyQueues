module

public import ButterflyQueues.StationaryComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Stationary Little's law from marked-arrival Campbell accounting

A packet is marked by its arrival time and total sojourn duration. Its presence
at time zero is the indicator of arrival <= 0 < departure. The integral over
possible arrival times of that indicator equals the duration. Tonelli and the
general marked-arrival Campbell formula therefore give mean population = rate
* Palm mean duration. Durations may depend on the entire queueing history;
there is no independence assumption on packet sojourn marks.

The general Campbell formula is an explicit input. This file does NOT derive
it from the butterfly's stationary marked Poisson construction. Similarly,
relating the event-accounting population to the actual network cut population
is an explicit application obligation. Neither the Little identity nor the
mean-delay comparison is assumed as a field.

External-source review: telltale's Classical/Families/LittlesLaw.lean explicitly
assumes LittleInput.law and only proves rearrangements. AppliedModelingLib's
Queueing/StationaryPerformance.lean derives means from response-tail inputs;
its Palm/Campbell development has a different queue/process infrastructure.
This file is an independent proof using mathlib's Tonelli and Lebesgue lemmas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ButterflyQueues
namespace LittleLaw

/-- A packet's arrival time and nonnegative, finite sojourn duration. Infinite
mean duration is allowed, even though each individual duration is finite. -/
abbrev PacketMark := ℝ × ℝ≥0

/-- Contribution to population at time zero: a <= 0 < a + duration.
The equivalent interval form makes the integration over arrival epochs direct. -/
noncomputable def presentAtZero (packet : PacketMark) : ℝ≥0∞ :=
  {event : PacketMark | -(event.2 : ℝ) < event.1 ∧ event.1 ≤ 0}.indicator
    (fun _ => 1) packet

/-- The population contribution is jointly measurable in arrival and duration. -/
theorem measurable_presentAtZero : Measurable presentAtZero := by
  apply measurable_const.indicator
  exact (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_snd).neg
    measurable_fst).inter (measurableSet_le measurable_fst measurable_const)

/-- A duration-d packet contributes d units of possible arrival epochs to the
population at zero. Endpoint conventions do not change Lebesgue measure. -/
theorem lintegral_presentAtZero (duration : ℝ≥0) :
    (∫⁻ arrival : ℝ, presentAtZero (arrival, duration)) = (duration : ℝ≥0∞) := by
  have hKernel : (fun arrival : ℝ => presentAtZero (arrival, duration)) =
      (Set.Ioc (-(duration : ℝ)) 0).indicator (fun _ => (1 : ℝ≥0∞)) := by
    rfl
  rw [hKernel, lintegral_indicator measurableSet_Ioc]
  simp only [setLIntegral_const, one_mul, Real.volume_Ioc, sub_neg_eq_add, zero_add,
    ENNReal.ofReal_coe_nnreal]

/-- A packet is present from its arrival, inclusive, until departure, exclusive. -/
noncomputable def presentAt (time : ℝ) (packet : PacketMark) : ℝ≥0∞ :=
  (Set.Ico packet.1 (packet.1 + (packet.2 : ℝ))).indicator (fun _ => 1) time

/-- Presence is measurable as a function of observation time. -/
theorem measurable_presentAt (packet : PacketMark) :
    Measurable (fun time => presentAt time packet) := by
  exact measurable_const.indicator measurableSet_Ico

/-- A packet contributes exactly its duration to the customer-time integral. -/
theorem lintegral_presentAt (packet : PacketMark) :
    (∫⁻ time : ℝ, presentAt time packet) = (packet.2 : ℝ≥0∞) := by
  change (∫⁻ time : ℝ,
    (Set.Ico packet.1 (packet.1 + (packet.2 : ℝ))).indicator (fun _ => 1) time) = _
  rw [lintegral_indicator measurableSet_Ico]
  simp only [setLIntegral_const, one_mul, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.ofReal_coe_nnreal]

/-- The two forms of the zero-time presence indicator agree. -/
theorem presentAtZero_eq_presentAt (packet : PacketMark) :
    presentAtZero packet = presentAt 0 packet := by
  classical
  have h : (-(packet.2 : ℝ) < packet.1 ∧ packet.1 ≤ 0) ↔
      (packet.1 ≤ 0 ∧ 0 < packet.1 + (packet.2 : ℝ)) := by
    constructor <;> rintro ⟨hLeft, hRight⟩ <;> constructor <;> linarith
  simp only [presentAtZero, presentAt, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ico, h]

/-- Sum a nonnegative observable over packet events. `Sum.inl ()` is an absent event,
so empty inputs and zero-rate models are permitted without dummy packets. -/
noncomputable def packetSum (observable : PacketMark → ℝ≥0∞)
    (packets : ℤ → (Unit ⊕ PacketMark)) : ℝ≥0∞ :=
  ∑' label, (packets label).elim (fun _ => 0) observable

/-- Deterministic customer-time accounting: area under the packet population
curve equals the sum of all packet sojourn durations. No stationarity,
independence, or service-discipline assumptions are needed. This applies to
finite packet sets via absent labels, and to infinite sums in the extended reals. -/
theorem customer_time_identity (packets : ℤ → (Unit ⊕ PacketMark)) :
    (∫⁻ time : ℝ, packetSum (presentAt time) packets) =
      packetSum (fun packet => (packet.2 : ℝ≥0∞)) packets := by
  unfold packetSum
  rw [lintegral_tsum]
  · apply tsum_congr
    intro label
    cases hPacket : packets label with
    | inl absent => simp
    | inr packet => exact lintegral_presentAt packet
  · intro label
    cases hPacket : packets label with
    | inl absent => exact aemeasurable_const
    | inr packet => exact (measurable_presentAt packet).aemeasurable

/-- General marked-arrival Campbell data. The Palm duration law describes a
typical arrival, not a duration observed at a typical time. The Campbell formula
holds for every nonnegative measurable mark observable; it is not Little's law.
Proving this data arises from the concrete network remains an application task. -/
structure CampbellArrivals (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  packets : Ω → ℤ → (Unit ⊕ PacketMark)
  measurable_packet : ∀ label, Measurable (fun ω => packets ω label)
  rate : ℝ≥0∞
  durationLaw : Measure ℝ≥0
  durationLaw_probability : IsProbabilityMeasure durationLaw
  campbell : ∀ (observable : PacketMark → ℝ≥0∞), Measurable observable →
    (∫⁻ ω, packetSum observable (packets ω) ∂μ) =
      rate * ∫⁻ arrival : ℝ, ∫⁻ duration : ℝ≥0, observable (arrival, duration) ∂durationLaw

namespace CampbellArrivals

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Population at zero, counting all arrivals whose sojourn covers zero. -/
noncomputable def populationAtZero (input : CampbellArrivals Ω μ) (ω : Ω) : ℝ≥0∞ :=
  packetSum presentAtZero (input.packets ω)

/-- Arrival-average (Palm) mean sojourn duration. -/
noncomputable def meanDelay (input : CampbellArrivals Ω μ) : ℝ≥0∞ :=
  ∫⁻ duration : ℝ≥0, (duration : ℝ≥0∞) ∂input.durationLaw

/-- Stationary Little's law derived from the general Campbell formula. The
proof allows infinite means and does not assume independent duration marks. -/
theorem little_law (input : CampbellArrivals Ω μ) :
    (∫⁻ ω, input.populationAtZero ω ∂μ) = input.rate * input.meanDelay := by
  let : IsProbabilityMeasure input.durationLaw := input.durationLaw_probability
  calc
    _ = input.rate * ∫⁻ arrival : ℝ, ∫⁻ duration : ℝ≥0,
        presentAtZero (arrival, duration) ∂input.durationLaw :=
      input.campbell presentAtZero measurable_presentAtZero
    _ = input.rate * ∫⁻ duration : ℝ≥0, (∫⁻ arrival : ℝ,
        presentAtZero (arrival, duration)) ∂input.durationLaw := by
      congr 1
      exact lintegral_lintegral_swap measurable_presentAtZero.aemeasurable
    _ = input.rate * input.meanDelay := by
      simp only [lintegral_presentAtZero, meanDelay]

end CampbellArrivals
end LittleLaw

namespace StationaryPopulation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Connect a stationary population observable to its concrete packet events.
Little's identity is now derived from Campbell plus packet-count accounting,
rather than supplied as a numerical hypothesis. -/
theorem mean_eq_rate_mul_delay (process : StationaryPopulation Ω μ)
    (input : LittleLaw.CampbellArrivals Ω μ)
    (hAccounting : ∀ᵐ ω ∂μ, process.value 0 ω = input.populationAtZero ω) :
    process.mean 0 = input.rate * input.meanDelay := by
  exact (lintegral_congr_ae hAccounting).trans input.little_law

end StationaryPopulation

namespace Butterfly.StationaryConversionLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {dimension : ℕ} {hDimension : 0 < dimension}
variable {family : Butterfly.EmptyStartConversionFamily Ω dimension hDimension}
variable {cut : Fin dimension}

/-- First-level conversion compares arrival-average stationary delay, using
proved Little identities from Campbell data and concrete population accounting.
The two Palm duration laws may differ, as may the identities at each departure. -/
theorem meanDelay_le_of_campbell (limit : Butterfly.StationaryConversionLimit μ family cut)
    (fifoInput mixedInput : LittleLaw.CampbellArrivals Ω μ)
    (hRate : fifoInput.rate = mixedInput.rate)
    (hPositive : fifoInput.rate ≠ 0) (hFinite : fifoInput.rate ≠ ⊤)
    (hFIFOAccounting : ∀ᵐ ω ∂μ, limit.fifo.value 0 ω = fifoInput.populationAtZero ω)
    (hMixedAccounting : ∀ᵐ ω ∂μ, limit.mixed.value 0 ω = mixedInput.populationAtZero ω) :
    fifoInput.meanDelay ≤ mixedInput.meanDelay := by
  apply limit.meanDelay_le fifoInput.rate fifoInput.meanDelay mixedInput.meanDelay
    hPositive hFinite
  · exact limit.fifo.mean_eq_rate_mul_delay fifoInput hFIFOAccounting
  · rw [hRate]
    exact limit.mixed.mean_eq_rate_mul_delay mixedInput hMixedAccounting

end Butterfly.StationaryConversionLimit
end ButterflyQueues
