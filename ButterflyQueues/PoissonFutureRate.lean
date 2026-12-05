module
public import ButterflyQueues.PoissonFutureStream
public import ButterflyQueues.BilateralRates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.PoissonFutureRate
open BilateralRenewal

theorem average_of_equivalent {a b : ℕ → ℝ} (h : TailCoupling.Equivalent a b) (mean : ℝ)
    (hB : Tendsto (fun n : ℕ => b n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 mean) := by
  obtain ⟨u, v, hEq⟩ := h
  have hShift : Tendsto (fun n : ℕ => a (n + u) / (n : ℝ)) atTop (𝓝 mean) := by
    have h := BilateralRates.average_add b mean hB v
    apply h.congr'
    exact Eventually.of_forall (fun n => congrArg (fun t : ℝ => t / (n : ℝ)) (congrFun hEq n).symm)
  have hRestore := BilateralRates.average_sub (fun n : ℕ => a (n + u)) mean hShift u
  apply hRestore.congr'
  filter_upwards [eventually_ge_atTop u] with n hn
  rw [Nat.sub_add_cancel hn]

/-- The ordered future of the actual Poisson source has the original
rate, after recovering the original equilibrium gaps and phase. -/
theorem ae_average {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      Tendsto (fun n : ℕ => PoissonFutureStream.stream μ n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae
      (EquilibriumExponential.anchor_future_average hr)
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  have hSample : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      Tendsto (fun n : ℕ => PoissonFutureStream.time pair n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) := by
    filter_upwards [hScaled] with pair hp
    have hShift := BilateralRates.average_add (fun n : ℕ => anchor pair.1 (n : ℤ)) (rate : ℝ)⁻¹ hp 1
    have hZero : Tendsto (fun n : ℕ => pair.2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := hShift.sub hZero
    simpa only [sub_zero, PoissonFutureStream.time, sub_div, Nat.cast_add, Nat.cast_one] using h
  exact (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae hSample
end ButterflyQueues.PoissonFutureRate
