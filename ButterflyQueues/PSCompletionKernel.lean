module
public import ButterflyQueues.PSFlightGeometry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PSCompletionKernel
open PSFlightGeometry
abbrev Coordinates (n : ℕ) := ℝ × (Fin n → ℝ)

def initialRegion (n : ℕ) : Set (Coordinates n) :=
  {data | 0 < data.1 ∧ data.1 < 1 ∧ ∀ i, data.1 < data.2 i ∧ data.2 i < 1}

def completionRegion (n : ℕ) : Set (Coordinates n) :=
  {data | 0 < data.1 ∧ data.1 < ((n + 1 : ℕ) : ℝ) ∧ ∀ i,
    0 < data.2 i ∧ data.2 i + data.1 / ((n + 1 : ℕ) : ℝ) < 1}

theorem measurableSet_initialRegion (n : ℕ) : MeasurableSet (initialRegion n) := by
  simp only [initialRegion, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter ?_)
  apply MeasurableSet.iInter
  intro i
  have hi : Measurable (fun data : Coordinates n => data.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_lt measurable_fst hi).inter (measurableSet_lt hi measurable_const)

theorem measurableSet_completionRegion (n : ℕ) : MeasurableSet (completionRegion n) := by
  simp only [completionRegion, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter ?_)
  apply MeasurableSet.iInter
  intro i
  have hi : Measurable (fun data : Coordinates n => data.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_lt measurable_const hi).inter
    (measurableSet_lt (hi.add (measurable_fst.div_const _)) measurable_const)

theorem flight_preimage (n : ℕ) : flight n ⁻¹' completionRegion n = initialRegion n := by
  ext data
  have hc : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hDiv : (((n + 1 : ℕ) : ℝ) * data.1) / ((n + 1 : ℕ) : ℝ) = data.1 := by field_simp
  change (0 < ((n + 1 : ℕ) : ℝ) * data.1 ∧
    ((n + 1 : ℕ) : ℝ) * data.1 < ((n + 1 : ℕ) : ℝ) ∧ ∀ i,
      0 < data.2 i - data.1 ∧ data.2 i - data.1 +
        (((n + 1 : ℕ) : ℝ) * data.1) / ((n + 1 : ℕ) : ℝ) < 1) ↔ _
  rw [hDiv]
  constructor
  · rintro ⟨h0, h1, hi⟩
    refine ⟨by nlinarith, by nlinarith, fun i => ?_⟩
    obtain ⟨hA, hB⟩ := hi i
    constructor <;> linarith
  · rintro ⟨h0, h1, hi⟩
    refine ⟨mul_pos hc h0, ?_, fun i => ?_⟩
    · nlinarith
    · obtain ⟨hA, hB⟩ := hi i
      constructor <;> linarith

/-- Joint completion-time/residual transport on the actual first-completion
cell. The restriction excludes simultaneous completions. -/
theorem completion_preserving (n : ℕ) :
    MeasurePreserving (flight n)
      ((((ENNReal.ofReal ((n + 1 : ℕ) : ℝ)) • (volume : Measure ℝ)).prod volume).restrict (initialRegion n))
      (((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).restrict (completionRegion n)) := by
  have hp := (flight_preserving n).restrict_preimage (measurableSet_completionRegion n)
  rw [flight_preimage] at hp
  exact hp

/-- The same identity includes the exact Poisson avoidance probability
throughout the flight, retaining the full remaining-residual observation. -/
theorem killed_completion_integral (n : ℕ) (rate : ℝ) (F : Coordinates n → ENNReal) (hF : Measurable F) :
    (∫⁻ data, ENNReal.ofReal (Real.exp (-rate * (((n + 1 : ℕ) : ℝ) * data.1))) * F (flight n data)
      ∂((((ENNReal.ofReal ((n + 1 : ℕ) : ℝ)) • (volume : Measure ℝ)).prod volume).restrict (initialRegion n))) =
    ∫⁻ data, ENNReal.ofReal (Real.exp (-rate * data.1)) * F data
      ∂(((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).restrict (completionRegion n)) := by
  have hObs : Measurable (fun data : Coordinates n => ENNReal.ofReal (Real.exp (-rate * data.1)) * F data) := by
    fun_prop
  exact (completion_preserving n).lintegral_comp hObs
end ButterflyQueues.PSCompletionKernel