module
public import ButterflyQueues.FullMeasureSubtype

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory

namespace ButterflyQueues.FullMeasurePullback

theorem preserving {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} (f : Ω → Ξ) (hf : MeasurePreserving f μ ν)
    (s : Set Ξ) (hs : MeasurableSet s) (hFull : ∀ᵐ ξ ∂ν, ξ ∈ s) :
    MeasurePreserving
      (fun ω : {ω : Ω // f ω ∈ s} => (⟨f ω.val, ω.property⟩ : s))
      (FullMeasureSubtype.law μ (f ⁻¹' s)) (FullMeasureSubtype.law ν s) := by
  have hPre : MeasurableSet (f ⁻¹' s) := hs.preimage hf.measurable
  have hSource := FullMeasureSubtype.inclusion_preserving hPre (hf.quasiMeasurePreserving.ae hFull)
  have hTarget := FullMeasureSubtype.inclusion_preserving hs hFull
  have hMap : Measurable (fun ω : {ω : Ω // f ω ∈ s} => (⟨f ω.val, ω.property⟩ : s)) :=
    (hf.measurable.comp measurable_subtypeVal).subtype_mk
  refine ⟨hMap, ?_⟩
  apply (MeasurableEmbedding.subtypeVal hs).map_injective
  rw [Measure.map_map measurable_subtypeVal hMap, hTarget.map_eq]
  exact (hf.comp hSource).map_eq

end ButterflyQueues.FullMeasurePullback
