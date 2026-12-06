module
public import ButterflyQueues.CycleReversal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.CycleLawTransport

def changeBase {A B : Type*} (f : A → B) (p : A × ℝ) : B × ℝ := (f p.1, p.2)

/-- Transport a length-biased, random-phase cycle measure along a map
which preserves the base law and the cycle duration. -/
theorem law_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (f : A → B) (hf : MeasurePreserving f μ ν)
    (roofA : A → ℝ) (roofB : B → ℝ) (hb : Measurable roofB)
    (hRoof : ∀ a, roofB (f a) = roofA a) (frequency : NNReal) :
    MeasurePreserving (changeBase f) (CycleReversal.law μ roofA frequency)
      (CycleReversal.law ν roofB frequency) := by
  have hp := hf.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hSet : Prod.map f id ⁻¹' CycleReversal.interior roofB = CycleReversal.interior roofA := by
    ext p
    simp only [CycleReversal.interior, Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, id_eq, hRoof]
  have hr := hp.restrict_preimage (CycleReversal.measurableSet_interior roofB hb)
  rw [hSet] at hr
  refine ⟨hr.measurable, ?_⟩
  change Measure.map (Prod.map f id) (_ • _) = _ • _
  rw [Measure.map_smul _ hr.measurable.aemeasurable, hr.map_eq]
end ButterflyQueues.CycleLawTransport