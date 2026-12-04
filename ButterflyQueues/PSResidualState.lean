module
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace ButterflyQueues.PSResidualState

/-- The finite residual-work state. Labels carry no routing decisions. -/
structure State where
  size : ℕ
  residual : Fin size → unitInterval

def State.code (state : State) : ℕ × (ℕ → unitInterval) :=
  (state.size, fun n => if h : n < state.size then state.residual ⟨n, h⟩ else 0)

instance : MeasurableSpace State := MeasurableSpace.comap State.code inferInstance

theorem State.measurable_code : Measurable State.code := comap_measurable _
theorem State.measurable_size : Measurable State.size := State.measurable_code.fst

abbrev Sample := ℕ × (ℕ → unitInterval)

def observe (sample : Sample) : State := ⟨sample.1, fun i => sample.2 i.val⟩

theorem measurable_observe : Measurable observe := by
  apply measurable_comap_iff.mpr
  refine measurable_fst.prodMk (measurable_pi_iff.mpr (fun n => ?_))
  change Measurable (fun sample : Sample => if n < sample.1 then sample.2 n else 0)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

def reverse (state : State) : State := ⟨state.size, fun i => unitInterval.symm (state.residual i)⟩

theorem reverse_reverse (state : State) : reverse (reverse state) = state := by
  cases state
  simp only [reverse, unitInterval.symm_symm]

theorem measurable_reverse : Measurable reverse := by
  apply measurable_comap_iff.mpr
  refine State.measurable_size.prodMk (measurable_pi_iff.mpr (fun n => ?_))
  have hTime := unitInterval.measurable_symm.comp
    ((measurable_pi_apply n).comp State.measurable_code.snd)
  have hEq : (fun s : State => (reverse s).code.2 n) = fun s =>
      if n < s.size then unitInterval.symm (s.code.2 n) else 0 := by
    funext s
    by_cases h : n < s.size <;> simp only [State.code, reverse, h, ↓reduceDIte, ↓reduceIte]
  change Measurable (fun s : State => (reverse s).code.2 n)
  rw [hEq]
  exact Measurable.ite (measurableSet_lt measurable_const State.measurable_size) hTime measurable_const

def reverseSample (sample : Sample) : Sample :=
  (sample.1, fun i => unitInterval.symm (sample.2 i))

theorem observe_reverse (sample : Sample) : observe (reverseSample sample) = reverse (observe sample) := rfl

noncomputable def uniformResiduals : Measure (ℕ → unitInterval) :=
  Measure.infinitePi (fun _ => (volume : Measure unitInterval))

instance : IsProbabilityMeasure uniformResiduals := by unfold uniformResiduals; infer_instance

/-- The candidate equilibrium distribution. Stationarity of the PS dynamics
is a separate theorem: it is not an assumption hidden in this definition. -/
noncomputable def samplingLaw (ρ : unitInterval) : Measure Sample :=
  (geometricMeasure (unitInterval.symm ρ)).prod uniformResiduals

instance (ρ : unitInterval) : IsProbabilityMeasure (samplingLaw ρ) := by
  unfold samplingLaw
  infer_instance

noncomputable def candidateLaw (ρ : unitInterval) : Measure State := (samplingLaw ρ).map observe

instance (ρ : unitInterval) : IsProbabilityMeasure (candidateLaw ρ) := by
  unfold candidateLaw
  infer_instance

theorem reverseSample_preserving (ρ : unitInterval) :
    MeasurePreserving reverseSample (samplingLaw ρ) (samplingLaw ρ) := by
  have hUniform : MeasurePreserving (fun u : ℕ → unitInterval => fun i => unitInterval.symm (u i))
      uniformResiduals uniformResiduals := by
    refine ⟨measurable_pi_iff.mpr (fun i => unitInterval.measurable_symm.comp (measurable_pi_apply i)), ?_⟩
    unfold uniformResiduals
    rw [Measure.infinitePi_map_pi _ (fun _ => unitInterval.measurable_symm)]
    simp_rw [unitInterval.measurePreserving_symm.map_eq]
  exact (MeasurePreserving.id (geometricMeasure (unitInterval.symm ρ))).prod hUniform

theorem reverse_preserving (ρ : unitInterval) :
    MeasurePreserving reverse (candidateLaw ρ) (candidateLaw ρ) := by
  refine ⟨measurable_reverse, ?_⟩
  unfold candidateLaw
  rw [Measure.map_map measurable_reverse measurable_observe]
  have hEq : reverse ∘ observe = observe ∘ reverseSample := funext (fun _ => rfl)
  rw [hEq, ← Measure.map_map measurable_observe (reverseSample_preserving ρ).measurable,
    (reverseSample_preserving ρ).map_eq]

theorem size_preserving (ρ : unitInterval) :
    MeasurePreserving State.size (candidateLaw ρ) (geometricMeasure (unitInterval.symm ρ)) := by
  refine ⟨State.measurable_size, ?_⟩
  unfold candidateLaw
  rw [Measure.map_map State.measurable_size measurable_observe]
  exact (measurePreserving_fst (μ := geometricMeasure (unitInterval.symm ρ)) (ν := uniformResiduals)).map_eq

def mass (ρ : unitInterval) (n : ℕ) : ℝ := (ρ : ℝ) ^ n * (1 - (ρ : ℝ))

theorem mass_nonneg (ρ : unitInterval) (n : ℕ) : 0 ≤ mass ρ n := by
  exact mul_nonneg (pow_nonneg ρ.property.1 n) (sub_nonneg.mpr ρ.property.2)

theorem mass_succ (ρ : unitInterval) (n : ℕ) : mass ρ (n + 1) = (ρ : ℝ) * mass ρ n := by
  simp only [mass, pow_succ]
  ring

theorem size_probability (ρ : unitInterval) (hρ : (ρ : ℝ) < 1) (n : ℕ) :
    candidateLaw ρ {state | state.size = n} = ENNReal.ofReal (mass ρ n) := by
  have hSuccess : unitInterval.symm ρ ≠ 0 := by
    intro h
    have he := congrArg (fun x : unitInterval => (x : ℝ)) h
    simp only [unitInterval.coe_symm_eq] at he
    change 1 - (ρ : ℝ) = 0 at he
    linarith
  have hMap := (size_preserving ρ).map_eq
  have hSet := congrArg (fun μ : Measure ℕ => μ {n}) hMap
  rw [Measure.map_apply State.measurable_size (measurableSet_singleton n),
    geometricMeasure_singleton hSuccess] at hSet
  change candidateLaw ρ {state | state.size = n} = _ at hSet
  simpa only [unitInterval.coe_symm_eq, mass, sub_sub_cancel] using hSet

theorem geometric_size_mean (ρ : unitInterval) (hρ : (ρ : ℝ) < 1) :
    ∫ n : ℕ, (n : ℝ) ∂geometricMeasure (unitInterval.symm ρ) = (ρ : ℝ) / (1 - (ρ : ℝ)) := by
  have hSuccess : unitInterval.symm ρ ≠ 0 := by
    intro h
    have he := congrArg (fun x : unitInterval => (x : ℝ)) h
    simp only [unitInterval.coe_symm_eq] at he
    change 1 - (ρ : ℝ) = 0 at he
    linarith
  rw [integral_geometricMeasure hSuccess]
  have hNorm : ‖(ρ : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ρ.property.1]
  have hSum := (hasSum_coe_mul_geometric_of_norm_lt_one hNorm).mul_right (1 - (ρ : ℝ))
  have hTerms : (fun n : ℕ => ((1 - (unitInterval.symm ρ : ℝ)) ^ n * (unitInterval.symm ρ : ℝ)) • (n : ℝ)) =
      fun n : ℕ => ((n : ℝ) * (ρ : ℝ) ^ n) * (1 - (ρ : ℝ)) := by
    funext n
    simp only [unitInterval.coe_symm_eq, sub_sub_cancel, smul_eq_mul]
    ring
  rw [hTerms, hSum.tsum_eq]
  have hNe : 1 - (ρ : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hρ)
  field_simp

theorem candidate_size_mean (ρ : unitInterval) (hρ : (ρ : ℝ) < 1) :
    ∫ state, (state.size : ℝ) ∂candidateLaw ρ = (ρ : ℝ) / (1 - (ρ : ℝ)) := by
  have h := integral_map (μ := candidateLaw ρ) State.measurable_size.aemeasurable
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable
  rw [(size_preserving ρ).map_eq] at h
  exact h.symm.trans (geometric_size_mean ρ hρ)

theorem candidate_size_integrable (ρ : unitInterval) (hρ : (ρ : ℝ) < 1) :
    Integrable (fun state : State => (state.size : ℝ)) (candidateLaw ρ) := by
  have hSuccess : unitInterval.symm ρ ≠ 0 := by
    intro h
    have he := congrArg (fun x : unitInterval => (x : ℝ)) h
    change 1 - (ρ : ℝ) = 0 at he
    linarith
  have hNorm : ‖(ρ : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ρ.property.1]
  have hSummable := ((hasSum_coe_mul_geometric_of_norm_lt_one hNorm).mul_right (1 - (ρ : ℝ))).summable
  have hIntegrable : Integrable (fun n : ℕ => (n : ℝ)) (geometricMeasure (unitInterval.symm ρ)) := by
    apply (integrable_geometricMeasure_iff hSuccess).mpr
    convert hSummable using 1
    funext n
    simp only [unitInterval.coe_symm_eq, sub_sub_cancel, Real.norm_natCast]
    ring
  exact (size_preserving ρ).integrable_comp_of_integrable hIntegrable

theorem count_geometric_boundary_balance (ρ : unitInterval) (n : ℕ) :
    mass ρ (n + 1) / (n + 1 : ℝ) = (ρ : ℝ) * mass ρ n / (n + 1 : ℝ) := by
  rw [mass_succ]

end ButterflyQueues.PSResidualState

