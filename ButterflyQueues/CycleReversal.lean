module
public import ButterflyQueues.CycleStationarity
public import ButterflyQueues.FullMeasureSubtype

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace ButterflyQueues.CycleReversal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def interior (roof : Ω → ℝ) : Set (Ω × ℝ) := {pair | 0 < pair.2 ∧ pair.2 < roof pair.1}

theorem measurableSet_interior (roof : Ω → ℝ) (hr : Measurable roof) :
    MeasurableSet (interior roof) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hr.comp measurable_fst))

def reverse (baseReverse : Ω → Ω) (roof : Ω → ℝ) (pair : Ω × ℝ) : Ω × ℝ :=
  (baseReverse pair.1, roof pair.1 - pair.2)

theorem reverse_involutive (baseReverse : Ω → Ω) (roof : Ω → ℝ)
    (hInv : Function.Involutive baseReverse) (hRoof : ∀ ω, roof (baseReverse ω) = roof ω) :
    Function.Involutive (reverse baseReverse roof) := by
  intro pair
  rcases pair with ⟨ω, t⟩
  simp only [reverse, hInv ω, hRoof, sub_sub_cancel]

theorem reverse_preserving (μ : Measure Ω) [SFinite μ]
    (baseReverse : Ω → Ω) (hb : MeasurePreserving baseReverse μ μ)
    (roof : Ω → ℝ) (hr : Measurable roof) :
    MeasurePreserving (reverse baseReverse roof) (μ.prod volume) (μ.prod volume) := by
  have hPhase : MeasurePreserving (fun pair : Ω × ℝ => (pair.1, roof pair.1 - pair.2))
      (μ.prod volume) (μ.prod volume) := by
    simpa only [id_eq] using (MeasurePreserving.id μ).skew_product
      (μc := (volume : Measure ℝ)) (μd := volume)
      (g := fun ω t => roof ω - t) ((hr.comp measurable_fst).sub measurable_snd)
      (Eventually.of_forall (fun ω => (volume.measurePreserving_sub_left (roof ω)).map_eq))
  exact (hb.prod (MeasurePreserving.id (volume : Measure ℝ))).comp hPhase

theorem reverse_interior_preserving (μ : Measure Ω) [SFinite μ]
    (baseReverse : Ω → Ω) (hb : MeasurePreserving baseReverse μ μ)
    (roof : Ω → ℝ) (hr : Measurable roof)
    (hRoof : ∀ ω, roof (baseReverse ω) = roof ω) :
    MeasurePreserving (reverse baseReverse roof)
      ((μ.prod volume).restrict (interior roof)) ((μ.prod volume).restrict (interior roof)) := by
  have hSet : reverse baseReverse roof ⁻¹' interior roof = interior roof := by
    ext pair
    simp only [Set.mem_preimage, interior, Set.mem_ofPred_eq, reverse, hRoof]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have h := (reverse_preserving μ baseReverse hb roof hr).restrict_preimage (measurableSet_interior roof hr)
  rw [hSet] at h
  exact h

noncomputable def law (μ : Measure Ω) (roof : Ω → ℝ) (frequency : ℝ≥0) : Measure (Ω × ℝ) :=
  (frequency : ℝ≥0∞) • (μ.prod volume).restrict (interior roof)

theorem law_reverse_preserving (μ : Measure Ω) [SFinite μ]
    (baseReverse : Ω → Ω) (hb : MeasurePreserving baseReverse μ μ)
    (roof : Ω → ℝ) (hr : Measurable roof)
    (hRoof : ∀ ω, roof (baseReverse ω) = roof ω) (frequency : ℝ≥0) :
    MeasurePreserving (reverse baseReverse roof) (law μ roof frequency) (law μ roof frequency) := by
  have h := reverse_interior_preserving μ baseReverse hb roof hr hRoof
  refine ⟨h.measurable, ?_⟩
  rw [law, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]

theorem law_probability (μ : Measure Ω) [SFinite μ]
    (roof : Ω → ℝ) (hr : Measurable roof) (frequency : ℝ≥0)
    (hMass : (frequency : ℝ≥0∞) * (∫⁻ ω, ENNReal.ofReal (roof ω) ∂μ) = 1) :
    IsProbabilityMeasure (law μ roof frequency) := by
  constructor
  rw [law, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Measure.prod_apply (measurableSet_interior roof hr)]
  convert hMass using 2
  apply lintegral_congr
  intro ω
  change volume (Set.Ioo 0 (roof ω)) = _
  rw [Real.volume_Ioo, sub_zero]

theorem interior_restrict_eq (μ : Measure Ω) [SFinite μ] (roof : Ω → ℝ) (hr : Measurable roof) :
    (μ.prod volume).restrict (interior roof) =
      (μ.prod volume).restrict (CycleStationarity.strip (fun _ => 0) roof) := by
  have hBoundary : (μ.prod volume) {pair : Ω × ℝ | pair.2 = roof pair.1} = 0 := by
    have hs : MeasurableSet {pair : Ω × ℝ | pair.2 = roof pair.1} :=
      measurableSet_eq_fun measurable_snd (hr.comp measurable_fst)
    rw [Measure.prod_apply hs]
    simp
  have hAvoid : ∀ᵐ pair : Ω × ℝ ∂μ.prod volume, pair.2 ≠ roof pair.1 := by
    rw [ae_iff]
    simpa only [not_not] using hBoundary
  apply Measure.restrict_congr_set
  filter_upwards [hAvoid] with pair hp
  change (0 < pair.2 ∧ pair.2 < roof pair.1) ↔ (0 < pair.2 ∧ pair.2 ≤ roof pair.1)
  exact and_congr_right (fun _ => lt_iff_le_and_ne.trans (and_iff_left hp))

theorem observable_law_eq_cycle (μ : Measure Ω) [SFinite μ] (roof : Ω → ℝ) (hr : Measurable roof)
    (frequency : ℝ≥0) (observe : Ω × ℝ → E) (ho : Measurable observe) :
    (law μ roof frequency).map observe = CycleStationarity.law μ observe roof frequency := by
  rw [law, CycleStationarity.law, CycleStationarity.window,
    Measure.map_smul _ ho.aemeasurable, interior_restrict_eq μ roof hr]

/-- This proves invariance of an entire path law when `E` is a path space.
Measure preservation on the length-biased, random-phase probability space is
derived here; it is not a premise of the observable-level theorem. -/
theorem observable_reverse_preserving (μ : Measure Ω) [SFinite μ]
    (baseReverse : Ω → Ω) (hb : MeasurePreserving baseReverse μ μ)
    (roof : Ω → ℝ) (hr : Measurable roof)
    (hRoof : ∀ ω, roof (baseReverse ω) = roof ω) (frequency : ℝ≥0)
    (observe : Ω × ℝ → E) (ho : Measurable observe)
    (pathReverse : E → E) (hp : Measurable pathReverse)
    (hPath : ∀ pair, observe (reverse baseReverse roof pair) = pathReverse (observe pair)) :
    MeasurePreserving pathReverse ((law μ roof frequency).map observe) ((law μ roof frequency).map observe) := by
  refine ⟨hp, ?_⟩
  have hEq : pathReverse ∘ observe = observe ∘ reverse baseReverse roof := funext (fun pair => (hPath pair).symm)
  rw [Measure.map_map hp ho, hEq, ← Measure.map_map ho
    (law_reverse_preserving μ baseReverse hb roof hr hRoof frequency).measurable,
    (law_reverse_preserving μ baseReverse hb roof hr hRoof frequency).map_eq]

end ButterflyQueues.CycleReversal
