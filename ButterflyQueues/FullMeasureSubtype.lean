module
public import ButterflyQueues.StationaryRouting
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory

namespace ButterflyQueues.FullMeasureSubtype
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}

noncomputable def law (μ : Measure Ω) (s : Set Ω) : Measure s := μ.comap Subtype.val

theorem inclusion_preserving (hs : MeasurableSet s) (hFull : ∀ᵐ ω ∂μ, ω ∈ s) :
    MeasurePreserving ((↑) : s → Ω) (law μ s) μ := by
  refine ⟨measurable_subtypeVal, ?_⟩
  change (μ.comap Subtype.val).map Subtype.val = μ
  rw [map_comap_subtypeVal hs, Measure.restrict_eq_self_of_ae_mem hFull]

theorem law_probability [IsProbabilityMeasure μ]
    (hs : MeasurableSet s) (hFull : ∀ᵐ ω ∂μ, ω ∈ s) : IsProbabilityMeasure (law μ s) := by
  have hMap : IsProbabilityMeasure ((law μ s).map ((↑) : s → Ω)) := by
    rw [(inclusion_preserving hs hFull).map_eq]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_subtypeVal.aemeasurable

def lift (T : Ω → Ω) (hClosed : ∀ ω ∈ s, T ω ∈ s) : s → s :=
  fun ω => ⟨T ω.val, hClosed ω.val ω.property⟩

theorem lift_preserving (hs : MeasurableSet s) (hFull : ∀ᵐ ω ∂μ, ω ∈ s)
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (hClosed : ∀ ω ∈ s, T ω ∈ s) :
    MeasurePreserving (lift T hClosed) (law μ s) (law μ s) := by
  have hLift : Measurable (lift T hClosed) :=
    (hT.measurable.comp measurable_subtypeVal).subtype_mk
  refine ⟨hLift, ?_⟩
  apply (MeasurableEmbedding.subtypeVal hs).map_injective
  rw [Measure.map_map measurable_subtypeVal hLift]
  have hFunction : ((↑) : s → Ω) ∘ lift T hClosed = T ∘ ((↑) : s → Ω) := rfl
  rw [hFunction, ← Measure.map_map hT.measurable measurable_subtypeVal,
    (inclusion_preserving hs hFull).map_eq, hT.map_eq]

end ButterflyQueues.FullMeasureSubtype
