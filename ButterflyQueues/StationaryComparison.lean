module

public import ButterflyQueues.CutPopulation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Basic.ENNReal.Inv

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

/-!
# Transferring first-level conversion to stationary expectations

This file proves a conditional stationary-limit theorem. It does not construct
stationary queueing processes or prove stability from a Poisson load bound.
A family of empty-start networks, coupled stationary limiting population
processes, and their almost-sure convergence must be supplied explicitly.
The finite-start comparison is derived from the actual network theorem.

The population is the total outstanding before a fixed level cut, not the
population of a particular queue. Delay means are arrival-average means, linked
to time-stationary populations by explicit Little-law hypotheses. No tagged
packet coupling or exchange of expectation and limit is assumed. Extended
nonnegative expectations allow infinite means without invalid subtraction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ButterflyQueues

/-- A nonnegative population process stationary under all real time shifts.
Stationarity is equality of laws of the entire coordinate process, not merely
equality of expectations. -/
structure StationaryPopulation (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  value : ℝ → Ω → ℝ≥0∞
  stationary : ∀ shift : ℝ, IdentDistrib
    (fun ω => fun t : ℝ => value (t + shift) ω)
    (fun ω => fun t : ℝ => value t ω) μ μ

namespace StationaryPopulation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A stationary process has the same population law at every time. -/
theorem marginal (process : StationaryPopulation Ω μ) (time : ℝ) :
    IdentDistrib (process.value time) (process.value 0) μ μ := by
  simpa only [Function.comp_def, zero_add] using
    (process.stationary time).comp (measurable_pi_apply (0 : ℝ))

/-- Extended nonnegative mean population. -/
noncomputable def mean (process : StationaryPopulation Ω μ) (time : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, process.value time ω ∂μ

/-- Stationarity makes the mean independent of observation time. -/
theorem mean_eq_zero (process : StationaryPopulation Ω μ) (time : ℝ) :
    process.mean time = process.mean 0 := by
  exact (process.marginal time).lintegral_eq

/-- A coupled order at one time compares stationary means at every time. -/
theorem mean_le_of_ae_zero_le (fifo mixed : StationaryPopulation Ω μ)
    (h : ∀ᵐ ω ∂μ, fifo.value 0 ω ≤ mixed.value 0 ω) (s t : ℝ) :
    fifo.mean s ≤ mixed.mean t := by
  rw [fifo.mean_eq_zero s, mixed.mean_eq_zero t]
  exact lintegral_mono_ae h

/-- Little's law transfers the population comparison to arrival-average delay
means at a common positive finite throughput. It is not proved in this file. -/
theorem meanDelay_le_of_little (fifo mixed : StationaryPopulation Ω μ)
    (h : ∀ᵐ ω ∂μ, fifo.value 0 ω ≤ mixed.value 0 ω)
    (rate fifoDelay mixedDelay : ℝ≥0∞) (hRate : rate ≠ 0) (hRateFinite : rate ≠ ⊤)
    (hLittleFIFO : fifo.mean 0 = rate * fifoDelay)
    (hLittleMixed : mixed.mean 0 = rate * mixedDelay) : fifoDelay ≤ mixedDelay := by
  have hMean := fifo.mean_le_of_ae_zero_le mixed h 0 0
  rw [hLittleFIFO, hLittleMixed] at hMean
  exact (ENNReal.mul_le_mul_iff_left hRate hRateFinite).mp
    (by simpa only [mul_comm] using hMean)

end StationaryPopulation

/-- Coupled almost-sure limits preserve pointwise order. No convergence of
expectations or uniform integrability is required for this order argument. -/
theorem ae_le_of_ordered_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (fifo mixed : ℕ → Ω → ℝ≥0∞) (fifoLimit mixedLimit : Ω → ℝ≥0∞)
    (hOrder : ∀ n ω, fifo n ω ≤ mixed n ω)
    (hFIFO : ∀ᵐ ω ∂μ, Tendsto (fun n => fifo n ω) atTop (𝓝 (fifoLimit ω)))
    (hMixed : ∀ᵐ ω ∂μ, Tendsto (fun n => mixed n ω) atTop (𝓝 (mixedLimit ω))) :
    ∀ᵐ ω ∂μ, fifoLimit ω ≤ mixedLimit ω := by
  filter_upwards [hFIFO, hMixed] with ω hF hP
  exact le_of_tendsto_of_tendsto' hF hP (fun n => hOrder n ω)

namespace Butterfly

/-- A family of coupled networks started empty on increasingly long windows.
Constructing it as consistent truncations of a two-sided marked Poisson input
is a separate task. Each member already carries genuine first-level PS traces. -/
structure EmptyStartConversionFamily (Ω : Type*) (dimension : ℕ) (hDimension : 0 < dimension) where
  routing : ℕ → Ω → Routing dimension
  external : ℕ → Ω → ExternalArrivals dimension
  ps : ∀ n ω, FirstLevelPS hDimension (routing n ω) (external n ω)
  ordered : ∀ n ω address, Monotone (external n ω address)
  nonneg : ∀ n ω address k, 0 ≤ external n ω address k
  external_finite : ∀ n ω time, (sourceEvents (external n ω) time).Finite
  horizon : ℕ → ℝ
  horizon_nonneg : ∀ n, 0 ≤ horizon n
  horizon_tendsto : Tendsto horizon atTop atTop

namespace EmptyStartConversionFamily

variable {Ω : Type*} {dimension : ℕ} {hDimension : 0 < dimension}

/-- FIFO population observed at the end of each empty-start window. -/
noncomputable def fifoPopulation (family : EmptyStartConversionFamily Ω dimension hDimension)
    (cut : Fin dimension) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (cutPopulation (family.external n ω)
    (fifoDepartures (family.routing n ω) (family.external n ω)) cut (family.horizon n) : ℕ)

/-- Mixed first-level PS / downstream FIFO population for the same window. -/
noncomputable def mixedPopulation (family : EmptyStartConversionFamily Ω dimension hDimension)
    (cut : Fin dimension) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (cutPopulation (family.external n ω)
    (firstPSNetworkDepartures (family.ps n ω)) cut (family.horizon n) : ℕ)

/-- The finite-window order is a consequence of the proved network comparison. -/
theorem population_le (family : EmptyStartConversionFamily Ω dimension hDimension)
    (cut : Fin dimension) (n : ℕ) (ω : Ω) :
    family.fifoPopulation cut n ω ≤ family.mixedPopulation cut n ω := by
  unfold fifoPopulation mixedPopulation
  exact_mod_cast fifoCutPopulation_le_firstLevelPS (family.ps n ω)
    (family.ordered n ω) (family.nonneg n ω) cut (family.horizon n)

end EmptyStartConversionFamily

/-- The precise outstanding stability input: jointly coupled stationary
population processes obtained as almost-sure limits of the empty-start family.
Neither the limiting order nor the expectation comparison is assumed here. -/
structure StationaryConversionLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {dimension : ℕ} {hDimension : 0 < dimension}
    (family : EmptyStartConversionFamily Ω dimension hDimension) (cut : Fin dimension) where
  fifo : StationaryPopulation Ω μ
  mixed : StationaryPopulation Ω μ
  fifo_limit : ∀ᵐ ω ∂μ,
    Tendsto (fun n => family.fifoPopulation cut n ω) atTop (𝓝 (fifo.value 0 ω))
  mixed_limit : ∀ᵐ ω ∂μ,
    Tendsto (fun n => family.mixedPopulation cut n ω) atTop (𝓝 (mixed.value 0 ω))

namespace StationaryConversionLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {dimension : ℕ} {hDimension : 0 < dimension}
variable {family : EmptyStartConversionFamily Ω dimension hDimension} {cut : Fin dimension}

/-- Eventual agreement with stationary systems is a sufficient convergence
criterion. A future regeneration proof can supply these agreement hypotheses. -/
noncomputable def of_coalescence (fifo mixed : StationaryPopulation Ω μ)
    (hFIFO : ∀ᵐ ω ∂μ, ∃ bound : ℕ, ∀ n, bound ≤ n →
      family.fifoPopulation cut n ω = fifo.value 0 ω)
    (hMixed : ∀ᵐ ω ∂μ, ∃ bound : ℕ, ∀ n, bound ≤ n →
      family.mixedPopulation cut n ω = mixed.value 0 ω) :
    StationaryConversionLimit μ family cut where
  fifo := fifo
  mixed := mixed
  fifo_limit := by
    filter_upwards [hFIFO] with ω hω
    obtain ⟨bound, hBound⟩ := hω
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.mpr ⟨bound, fun n hn => (hBound n hn).symm⟩
  mixed_limit := by
    filter_upwards [hMixed] with ω hω
    obtain ⟨bound, hBound⟩ := hω
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.mpr ⟨bound, fun n hn => (hBound n hn).symm⟩

/-- First-level conversion increases the stationary coupled cut population,
provided the specified coupled stationary limits exist. -/
theorem population_le_ae (limit : StationaryConversionLimit μ family cut) :
    ∀ᵐ ω ∂μ, limit.fifo.value 0 ω ≤ limit.mixed.value 0 ω := by
  exact ae_le_of_ordered_limits _ _ _ _ (family.population_le cut)
    limit.fifo_limit limit.mixed_limit

/-- Consequently the stationary mean population comparison holds. This also
allows infinite means; finite means are needed only for later subtraction. -/
theorem meanPopulation_le (limit : StationaryConversionLimit μ family cut) (s t : ℝ) :
    limit.fifo.mean s ≤ limit.mixed.mean t := by
  exact limit.fifo.mean_le_of_ae_zero_le limit.mixed limit.population_le_ae s t

/-- Under common-throughput Little identities, stationary mean delay to the
cut cannot decrease when the first level changes from FIFO to PS. The delay
means use arrival-average sampling, not a matched-packet pathwise comparison. -/
theorem meanDelay_le (limit : StationaryConversionLimit μ family cut)
    (rate fifoDelay mixedDelay : ℝ≥0∞) (hRate : rate ≠ 0) (hRateFinite : rate ≠ ⊤)
    (hLittleFIFO : limit.fifo.mean 0 = rate * fifoDelay)
    (hLittleMixed : limit.mixed.mean 0 = rate * mixedDelay) : fifoDelay ≤ mixedDelay := by
  exact limit.fifo.meanDelay_le_of_little limit.mixed limit.population_le_ae
    rate fifoDelay mixedDelay hRate hRateFinite hLittleFIFO hLittleMixed

/-- With finite mixed mean delay, the comparison also holds for ordinary
real-valued means, and the FIFO mean delay is finite. -/
theorem realMeanDelay_le (limit : StationaryConversionLimit μ family cut)
    (rate fifoDelay mixedDelay : ℝ≥0∞) (hRate : rate ≠ 0) (hRateFinite : rate ≠ ⊤)
    (hLittleFIFO : limit.fifo.mean 0 = rate * fifoDelay)
    (hLittleMixed : limit.mixed.mean 0 = rate * mixedDelay)
    (hFinite : mixedDelay ≠ ⊤) :
    fifoDelay ≠ ⊤ ∧ fifoDelay.toReal ≤ mixedDelay.toReal := by
  have h := limit.meanDelay_le rate fifoDelay mixedDelay hRate hRateFinite
    hLittleFIFO hLittleMixed
  exact ⟨ne_top_of_le_ne_top hFinite h, ENNReal.toReal_mono hFinite h⟩

/-- A finite mixed mean population ensures the FIFO mean is finite too. -/
theorem fifo_mean_lt_top (limit : StationaryConversionLimit μ family cut)
    (hFinite : limit.mixed.mean 0 < ⊤) : limit.fifo.mean 0 < ⊤ := by
  exact lt_of_le_of_lt (limit.meanPopulation_le 0 0) hFinite

end StationaryConversionLimit
end Butterfly
end ButterflyQueues
