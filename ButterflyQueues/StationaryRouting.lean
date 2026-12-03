module
public import ButterflyQueues.RoutingInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Routing marks under random changes of arrival labels

Changing the real-time origin relabels each local integer-indexed arrival
stream. A deterministic or input-dependent integer shift of each fresh iid
routing sequence preserves its product law. The random relabeling is allowed
to depend on upstream traffic, but not on those fresh routing sequences.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter

namespace ButterflyQueues.StationaryRouting

def shift (marks : ℤ → Bool) (offset : ℤ) : ℤ → Bool := fun i => marks (i + offset)

theorem measurable_shift (offset : ℤ) : Measurable (fun marks => shift marks offset) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply (i + offset)

theorem shift_preserving (p : unitInterval) (offset : ℤ) :
    MeasurePreserving (fun marks => shift marks offset)
      (QueueInput.inputLaw (bernoulliMeasure true false p))
      (QueueInput.inputLaw (bernoulliMeasure true false p)) := by
  refine ⟨measurable_shift offset, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => bernoulliMeasure true false p)
    (f := fun i : ℤ => i + offset) (fun _ _ h => add_right_cancel h)

def shiftFamily {ι : Type*} (marks : ι → ℤ → Bool) (offset : ι → ℤ) : ι → ℤ → Bool :=
  fun i => shift (marks i) (offset i)

theorem measurable_shiftFamily {ι : Type*} (offset : ι → ℤ) :
    Measurable (fun marks => shiftFamily marks offset) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_shift (offset i)).comp (measurable_pi_apply i)

theorem shiftFamily_preserving (ι : Type*) (p : unitInterval) (offset : ι → ℤ) :
    MeasurePreserving (fun marks => shiftFamily marks offset)
      (QueueInput.routingInputLaw ι p) (QueueInput.routingInputLaw ι p) := by
  refine ⟨measurable_shiftFamily offset, ?_⟩
  change (Measure.infinitePi (fun _ : ι => QueueInput.inputLaw
      (bernoulliMeasure true false p))).map
      (fun marks i => shift (marks i) (offset i)) = _
  rw [Measure.infinitePi_map_pi _ (fun i => measurable_shift (offset i))]
  simp_rw [(shift_preserving p _).map_eq]
  rfl

theorem measurable_random_shiftFamily {Ω ι : Type*} [MeasurableSpace Ω]
    (offset : Ω → ι → ℤ) (hOffset : ∀ i, Measurable (fun ω => offset ω i)) :
    Measurable (fun pair : Ω × (ι → ℤ → Bool) => shiftFamily pair.2 (offset pair.1)) := by
  have hEval : Measurable (fun pair : ℤ × (ℤ → Bool) => pair.2 pair.1) :=
    measurable_from_prod_countable_right (fun i => measurable_pi_apply i)
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro n
  exact hEval.comp ((measurable_const.add ((hOffset i).comp measurable_fst)).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

/-- The triangular time-shift transformation preserves the joint law of
upstream input and fresh local routing marks, even though its label offsets
depend on that upstream input. -/
theorem skew_preserving {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] (p : unitInterval) (timeShift : Ω → Ω)
    (hShift : MeasurePreserving timeShift μ μ)
    (offset : Ω → ι → ℤ) (hOffset : ∀ i, Measurable (fun ω => offset ω i)) :
    MeasurePreserving
      (fun pair : Ω × (ι → ℤ → Bool) =>
        (timeShift pair.1, shiftFamily pair.2 (offset pair.1)))
      (μ.prod (QueueInput.routingInputLaw ι p))
      (μ.prod (QueueInput.routingInputLaw ι p)) := by
  exact hShift.skew_product (measurable_random_shiftFamily offset hOffset)
    (Eventually.of_forall (fun ω => (shiftFamily_preserving ι p (offset ω)).map_eq))

end ButterflyQueues.StationaryRouting
