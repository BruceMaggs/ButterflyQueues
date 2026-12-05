module
public import ButterflyQueues.PoissonRemainingKernel
public import ButterflyQueues.LCFSTreeParser

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSArrivalClock
open PoissonRemainingKernel

def density (rate a x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (rate * Real.exp (-rate * (x - a)))

theorem measurable_density (rate a : ℝ) : Measurable (density rate a) := by
  unfold density
  fun_prop

theorem shifted_exponential (rate a : ℝ) :
    (expMeasure rate).map (fun gap => a + gap) =
      (volume : Measure ℝ).withDensity (fun x => exponentialPDF rate (x - a)) := by
  have hw : Measurable (fun x : ℝ => exponentialPDF rate (x - a)) :=
    (measurable_exponentialPDFReal rate).ennreal_ofReal.comp (measurable_id.sub_const a)
  have hDensity : exponentialPDF rate = (fun x => exponentialPDF rate (x - a)) ∘ (fun gap => a + gap) := by
    funext gap
    simp only [Function.comp_apply, add_sub_cancel_left]
  change ((volume : Measure ℝ).withDensity (exponentialPDF rate)).map (fun gap => a + gap) = _
  have hShift : Measurable (fun gap : ℝ => a + gap) := measurable_const.add measurable_id
  have hMP : MeasurePreserving (fun gap : ℝ => a + gap) (volume : Measure ℝ) volume :=
    measurePreserving_add_left volume a
  conv_lhs => rw [hDensity]
  rw [ExponentialOrigin.map_withDensity_comp _ _ hShift _ hw, hMP.map_eq]

theorem translated_censored (rate a b : ℝ) :
    ((expMeasure rate).restrict (Set.Iio (b - a))).map (fun gap => a + gap) =
      ((volume : Measure ℝ).restrict (Set.Ioc a b)).withDensity (density rate a) := by
  have hp : (fun gap : ℝ => a + gap) ⁻¹' Set.Iio b = Set.Iio (b - a) := by
    ext gap
    change a + gap < b ↔ gap < b - a
    constructor <;> intro h <;> linarith
  have hShift : Measurable (fun gap : ℝ => a + gap) := measurable_const.add measurable_id
  rw [← hp, ← Measure.restrict_map hShift measurableSet_Iio,
    shifted_exponential, restrict_withDensity measurableSet_Iio]
  have hD : (fun x : ℝ => exponentialPDF rate (x - a)) = (Set.Ici a).indicator (density rate a) := by
    funext x
    by_cases hx : a ≤ x
    · rw [Set.indicator_of_mem hx, exponentialPDF_of_nonneg (sub_nonneg.mpr hx)]
      unfold density
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx, exponentialPDF_of_neg (by linarith)]
  rw [hD, withDensity_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hInter : Set.Ici a ∩ Set.Iio b = Set.Ico a b := rfl
  rw [hInter, restrict_Ico_eq_restrict_Ioc]

theorem remaining_map_val (a : unitInterval) :
    (remaining a).map (fun x : unitInterval => (x : ℝ)) =
      (volume : Measure ℝ).restrict (Set.Ioc (a : ℝ) 1) := by
  have hp : (fun x : unitInterval => (x : ℝ)) ⁻¹' Set.Ioi (a : ℝ) = Set.Ioi a := rfl
  have hVal : Measurable (fun x : unitInterval => (x : ℝ)) := measurable_subtypeVal
  rw [remaining, ← hp, ← Measure.restrict_map hVal measurableSet_Ioi,
    unitInterval.measurePreserving_subtypeVal.map_eq, Measure.restrict_restrict measurableSet_Ioi]
  congr 1
  ext x
  change ((a : ℝ) < x ∧ 0 ≤ x ∧ x ≤ 1) ↔ ((a : ℝ) < x ∧ x ≤ 1)
  constructor
  · intro h; exact ⟨h.1, h.2.2⟩
  · intro h; exact ⟨h.1, (le_of_lt (lt_of_le_of_lt a.property.1 h.1)), h.2⟩

def mark (a : unitInterval) (gap : ℝ) : unitInterval := LCFSTreeParser.clipMark ((a : ℝ) + gap)

theorem measurable_mark (a : unitInterval) : Measurable (mark a) :=
  LCFSTreeParser.measurable_clipMark.comp (measurable_const.add measurable_id)

theorem mark_exact (a : unitInterval) (gap : ℝ) (hg : 0 ≤ gap) (hb : gap < 1 - (a : ℝ)) :
    (mark a gap : ℝ) = (a : ℝ) + gap :=
  LCFSTreeParser.clipMark_eq _ ⟨add_nonneg a.property.1 hg, by linarith⟩

/-- Exact pushforward of the actual external exponential arrival branch
to the parent's next own-service mark. Endpoint conventions agree as
measures, including the fully served boundary. -/
theorem arrival_mark_law {rate : ℝ} (hr : 0 < rate) (a : unitInterval) :
    ((expMeasure rate).restrict (Set.Iio (1 - (a : ℝ)))).map (mark a) =
      (remaining a).withDensity (fun x => density rate (a : ℝ) (x : ℝ)) := by
  apply unitInterval.measurableEmbedding_subtypeVal.map_injective
  have hVal : Measurable (fun x : unitInterval => (x : ℝ)) := measurable_subtypeVal
  rw [Measure.map_map hVal (measurable_mark a)]
  have hMap : ((expMeasure rate).restrict (Set.Iio (1 - (a : ℝ)))).map
        ((fun x : unitInterval => (x : ℝ)) ∘ mark a) =
      ((expMeasure rate).restrict (Set.Iio (1 - (a : ℝ)))).map (fun gap => (a : ℝ) + gap) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem measurableSet_Iio,
      ae_restrict_of_ae (QueueInput.expMeasure_ae_pos hr)] with gap hb hg
    exact mark_exact a gap hg.le hb
  rw [hMap, translated_censored]
  have hWeight : (fun x : unitInterval => density rate (a : ℝ) (x : ℝ)) =
      density rate (a : ℝ) ∘ (fun x : unitInterval => (x : ℝ)) := rfl
  rw [hWeight, ExponentialOrigin.map_withDensity_comp _ _ hVal _ (measurable_density _ _),
    remaining_map_val]

end ButterflyQueues.LCFSArrivalClock
