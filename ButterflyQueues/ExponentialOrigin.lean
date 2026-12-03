module
public import ButterflyQueues.EquilibriumExponential
public import Mathlib.MeasureTheory.Group.Prod

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal NNReal

namespace ButterflyQueues.ExponentialOrigin

theorem map_withDensity_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → B) (hf : Measurable f)
    (weight : B → ℝ≥0∞) (hw : Measurable weight) :
    (μ.withDensity (weight ∘ f)).map f = (μ.map f).withDensity weight := by
  ext events hEvents
  rw [Measure.map_apply hf hEvents, withDensity_apply _ (hf hEvents),
    withDensity_apply _ hEvents, ← lintegral_indicator hEvents,
    lintegral_map (hw.indicator hEvents) hf, ← lintegral_indicator (hf hEvents)]
  apply lintegral_congr
  intro x
  by_cases h : f x ∈ events <;> simp [h]

def combine (pair : ℝ × ℝ) : ℝ × ℝ := (pair.1 + pair.2, pair.1)
def split (pair : ℝ × ℝ) : ℝ × ℝ := (pair.2, pair.1 - pair.2)

theorem measurable_combine : Measurable combine := by unfold combine; fun_prop
theorem measurable_split : Measurable split := by unfold split; fun_prop

theorem combine_preserving : MeasurePreserving combine
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have h := (measurePreserving_add_prod (volume : Measure ℝ) volume).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume))
  convert h using 1
  funext pair
  simp [combine, add_comm]

def region : Set (ℝ × ℝ) := {pair | 0 ≤ pair.2 ∧ pair.2 ≤ pair.1}

theorem measurableSet_region : MeasurableSet region :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)

noncomputable def density (rate : ℝ) (pair : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 ≤ pair.2 ∧ pair.2 ≤ pair.1 then
    ENNReal.ofReal rate * exponentialPDF rate pair.1 else 0

theorem measurable_density (rate : ℝ) : Measurable (density rate) := by
  exact Measurable.ite measurableSet_region
    (measurable_const.mul ((measurable_exponentialPDFReal rate).ennreal_ofReal.comp measurable_fst))
    measurable_const

theorem density_combine {rate : ℝ} (hr : 0 < rate) (pair : ℝ × ℝ) :
    density rate (combine pair) = exponentialPDF rate pair.1 * exponentialPDF rate pair.2 := by
  rcases pair with ⟨a, b⟩
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hRegion : 0 ≤ a ∧ a ≤ a + b := ⟨ha, by linarith⟩
      change (if 0 ≤ a ∧ a ≤ a + b then
        ENNReal.ofReal rate * exponentialPDF rate (a + b) else 0) = _
      rw [ite_eq_left hRegion, exponentialPDF_of_nonneg (add_nonneg ha hb),
        exponentialPDF_of_nonneg ha, exponentialPDF_of_nonneg hb,
        ← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le)]
      congr 1
      have hExp : Real.exp (-(rate * (a + b))) =
          Real.exp (-(rate * a)) * Real.exp (-(rate * b)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hExp]
      ring
    · have hRegion : ¬(0 ≤ a ∧ a ≤ a + b) := by rintro ⟨_, h⟩; linarith
      change (if 0 ≤ a ∧ a ≤ a + b then _ else 0) = _
      rw [ite_eq_right hRegion, exponentialPDF_of_neg (lt_of_not_ge hb), mul_zero]
  · have hRegion : ¬(0 ≤ a ∧ a ≤ a + b) := by rintro ⟨h, _⟩; exact ha h
    change (if 0 ≤ a ∧ a ≤ a + b then _ else 0) = _
    rw [ite_eq_right hRegion, exponentialPDF_of_neg (lt_of_not_ge ha), zero_mul]

/-- The length-biased interval and its uniform phase, expressed as gap and
age, have this joint density. -/
noncomputable def gapAgeLaw (rate : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).withDensity (density rate)

theorem independent_exponentials_combine {rate : ℝ} (hr : 0 < rate) :
    ((expMeasure rate).prod (expMeasure rate)).map combine = gapAgeLaw rate := by
  have hPDF : Measurable (exponentialPDF rate) :=
    (measurable_exponentialPDFReal rate).ennreal_ofReal
  have hProd : (expMeasure rate).prod (expMeasure rate) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun pair : ℝ × ℝ => exponentialPDF rate pair.1 * exponentialPDF rate pair.2) := by
    exact prod_withDensity hPDF hPDF
  rw [hProd]
  have hDensity : (fun pair : ℝ × ℝ => exponentialPDF rate pair.1 * exponentialPDF rate pair.2) =
      density rate ∘ combine := by funext pair; exact (density_combine hr pair).symm
  rw [hDensity, map_withDensity_comp _ combine measurable_combine _ (measurable_density rate),
    combine_preserving.map_eq]
  rfl

/-- The age and residual waiting time at a real-time observation origin are
independent exponential variables, rather than a single exponential interval
split by an independent uniform fraction. -/
theorem gapAgeLaw_split {rate : ℝ} (hr : 0 < rate) :
    (gapAgeLaw rate).map split = (expMeasure rate).prod (expMeasure rate) := by
  rw [← independent_exponentials_combine hr, Measure.map_map measurable_split measurable_combine]
  have hInverse : split ∘ combine = id := by
    funext pair
    rcases pair with ⟨a, b⟩
    simp [split, combine]
  rw [hInverse, Measure.map_id]

def cycleRegion : Set (ℝ × ℝ) := {pair | 0 < pair.2 ∧ pair.2 ≤ pair.1}

theorem measurableSet_cycleRegion : MeasurableSet cycleRegion :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)

theorem gapAgeLaw_eq_cycle {rate : ℝ} (hr : 0 < rate) :
    gapAgeLaw rate = ENNReal.ofReal rate •
      (((expMeasure rate).prod (volume : Measure ℝ)).restrict cycleRegion) := by
  have := isProbabilityMeasure_expMeasure hr
  have hPDF : Measurable (exponentialPDF rate) :=
    (measurable_exponentialPDFReal rate).ennreal_ofReal
  have hClosed : ENNReal.ofReal rate •
      (((expMeasure rate).prod (volume : Measure ℝ)).restrict region) = gapAgeLaw rate := by
    change ENNReal.ofReal rate •
      (((volume.withDensity (exponentialPDF rate)).prod volume).restrict region) = _
    rw [prod_withDensity_left hPDF, restrict_withDensity measurableSet_region,
      ← withDensity_indicator measurableSet_region,
      ← withDensity_smul' (ENNReal.ofReal rate) _ ENNReal.ofReal_ne_top]
    apply congrArg (fun f => ((volume : Measure ℝ).prod volume).withDensity f)
    funext pair
    by_cases h : 0 ≤ pair.2 ∧ pair.2 ≤ pair.1 <;>
      simp [density, region, h, smul_eq_mul]
  have hNoZero : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff]
  have hPhase := (Measure.quasiMeasurePreserving_snd
    (μ := expMeasure rate) (ν := (volume : Measure ℝ))).ae hNoZero
  have hRegion : region =ᵐ[(expMeasure rate).prod (volume : Measure ℝ)] cycleRegion := by
    filter_upwards [hPhase] with pair hPair
    change (0 ≤ pair.2 ∧ pair.2 ≤ pair.1) ↔ (0 < pair.2 ∧ pair.2 ≤ pair.1)
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨lt_of_le_of_ne hA hPair.symm, hB⟩
    · rintro ⟨hA, hB⟩
      exact ⟨hA.le, hB⟩
  rw [Measure.restrict_congr_set hRegion] at hClosed
  exact hClosed.symm

end ButterflyQueues.ExponentialOrigin
