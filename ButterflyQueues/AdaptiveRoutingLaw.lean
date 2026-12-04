module
public import ButterflyQueues.TailCoupling
public import ButterflyQueues.SourceRoutingFactorization
public import ButterflyQueues.FullMeasureSubtype

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal

namespace ButterflyQueues.AdaptiveRoutingLaw

variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

noncomputable def observe (history : Ω → E) (offset : Ω → ι → ℤ)
    (pair : Ω × (ι → ℤ → Bool)) : E × (ι → ℤ → Bool) :=
  (history pair.1, StationaryRouting.shiftFamily pair.2 (offset pair.1))

/-- Fresh local routing arrays stay iid and independent of the *entire*
observed upstream history after any upstream-measurable relabeling. -/
theorem observe_preserving {μ : Measure Ω} [IsProbabilityMeasure μ] (p : unitInterval)
    (history : Ω → E) (hHistory : Measurable history)
    (offset : Ω → ι → ℤ) (hOffset : ∀ v, Measurable (fun ω => offset ω v)) :
    MeasurePreserving (observe history offset)
      (μ.prod (QueueInput.routingInputLaw ι p))
      ((μ.map history).prod (QueueInput.routingInputLaw ι p)) := by
  have hHistoryMap : MeasurePreserving history μ (μ.map history) := ⟨hHistory, rfl⟩
  have hSkew := StationaryRouting.skew_preserving p id (MeasurePreserving.id μ) offset hOffset
  exact (hHistoryMap.prod (MeasurePreserving.id (QueueInput.routingInputLaw ι p))).comp hSkew

noncomputable def naturalRoutingLaw (ι : Type*) (p : unitInterval) : Measure (ι → ℕ → Bool) :=
  Measure.infinitePi (fun _ : ι => Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p))

def naturalMarks (marks : ι → ℤ → Bool) : ι → ℕ → Bool := fun v n => marks v (n : ℤ)

theorem naturalMarks_preserving (ι : Type*) (p : unitInterval) :
    MeasurePreserving (@naturalMarks ι) (QueueInput.routingInputLaw ι p)
      (naturalRoutingLaw ι p) := by
  have hOne : MeasurePreserving (fun marks : ℤ → Bool => fun n : ℕ => marks (n : ℤ))
      (QueueInput.inputLaw (bernoulliMeasure true false p))
      (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)) := by
    refine ⟨measurable_pi_iff.mpr (fun n => measurable_pi_apply (n : ℤ)), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => bernoulliMeasure true false p)
      (f := fun n : ℕ => (n : ℤ)) (by
        intro i j h
        change (i : ℤ) = (j : ℤ) at h
        exact_mod_cast h)
  refine ⟨measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    (measurable_pi_apply (n : ℤ)).comp (measurable_pi_apply v))), ?_⟩
  change (Measure.infinitePi (fun _ : ι => QueueInput.inputLaw (bernoulliMeasure true false p))).map
    (fun (marks : ι → ℤ → Bool) (v : ι) (n : ℕ) => marks v (n : ℤ)) = _
  have hMap := Measure.infinitePi_map_pi
    (μ := fun _ : ι => QueueInput.inputLaw (bernoulliMeasure true false p))
    (fun _ : ι => hOne.measurable)
  simp_rw [hOne.map_eq] at hMap
  exact hMap

noncomputable def observeNatural (history : Ω → E) (offset : Ω → ι → ℤ)
    (pair : Ω × (ι → ℤ → Bool)) : E × (ι → ℕ → Bool) :=
  (history pair.1, naturalMarks (StationaryRouting.shiftFamily pair.2 (offset pair.1)))

theorem observeNatural_preserving {μ : Measure Ω} [IsProbabilityMeasure μ] (p : unitInterval)
    (history : Ω → E) (hHistory : Measurable history)
    (offset : Ω → ι → ℤ) (hOffset : ∀ v, Measurable (fun ω => offset ω v)) :
    MeasurePreserving (observeNatural history offset)
      (μ.prod (QueueInput.routingInputLaw ι p))
      ((μ.map history).prod (naturalRoutingLaw ι p)) :=
  ((MeasurePreserving.id (μ.map history)).prod (naturalMarks_preserving ι p)).comp
    (observe_preserving p history hHistory offset hOffset)

/-- Restricting to the existing probability-one regularity set does not
change the joint routing/history law. This applies to downstream GoodSample. -/
theorem observeNatural_good_preserving {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : unitInterval) (history : Ω → E) (hHistory : Measurable history)
    (offset : Ω → ι → ℤ) (hOffset : ∀ v, Measurable (fun ω => offset ω v))
    (s : Set (Ω × (ι → ℤ → Bool))) (hs : MeasurableSet s)
    (hFull : ∀ᵐ pair ∂μ.prod (QueueInput.routingInputLaw ι p), pair ∈ s) :
    MeasurePreserving (fun pair : s => observeNatural history offset pair.val)
      (FullMeasureSubtype.law (μ.prod (QueueInput.routingInputLaw ι p)) s)
      ((μ.map history).prod (naturalRoutingLaw ι p)) :=
  (observeNatural_preserving p history hHistory offset hOffset).comp
    (FullMeasureSubtype.inclusion_preserving hs hFull)

end ButterflyQueues.AdaptiveRoutingLaw
