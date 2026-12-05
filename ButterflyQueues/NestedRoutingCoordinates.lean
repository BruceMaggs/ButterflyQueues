module
public import ButterflyQueues.NestedRoutingLaw
public import Mathlib.MeasureTheory.Constructions.Pi
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ButterflyQueues.NestedRoutingCoordinates
open NestedRoutingLaw
variable {Ω ι : Type} [MeasurableSpace Ω]

def vectorLaw (ι : Type) (p : unitInterval) (n : ℕ) : Measure (Fin n → Marks ι) :=
  Measure.infinitePi (fun _ => QueueInput.routingInputLaw ι p)

instance vectorLaw_probability (ι : Type) (p : unitInterval) (n : ℕ) :
    IsProbabilityMeasure (vectorLaw ι p n) := by
  unfold vectorLaw
  infer_instance

def splitLast (ι : Type) (n : ℕ) : (Fin (n + 1) → Marks ι) ≃ᵐ (Fin n → Marks ι) × Marks ι :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Marks ι) (Fin.last n)).trans
    MeasurableEquiv.prodComm

theorem splitLast_apply (n : ℕ) (x : Fin (n + 1) → Marks ι) :
    splitLast ι n x = (fun i => x i.castSucc, x (Fin.last n)) := by
  change (fun i => x ((Fin.last n).succAbove i), x (Fin.last n)) = _
  rw [Fin.succAbove_last]

theorem splitLast_preserving (p : unitInterval) (n : ℕ) :
    MeasurePreserving (splitLast ι n) (vectorLaw ι p (n + 1))
      ((vectorLaw ι p n).prod (QueueInput.routingInputLaw ι p)) := by
  have h := Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => QueueInput.routingInputLaw ι p) (Fin.last n))
  unfold splitLast
  change MeasurePreserving
    (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Marks ι) (Fin.last n))
    (vectorLaw ι p (n + 1)) ((vectorLaw ι p n).prod (QueueInput.routingInputLaw ι p))
  simpa only [vectorLaw, Measure.infinitePi_eq_pi] using h

/-- Measurable coordinates for the entire nested routing history. -/
def flatten (Ω ι : Type) [MeasurableSpace Ω] :
    (n : ℕ) → History Ω ι n ≃ᵐ Ω × (Fin n → Marks ι)
  | 0 => {
      toFun := fun source => (source, fun i => Fin.elim0 i)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun pair => by
        change (pair.1, fun i : Fin 0 => (Fin.elim0 i : Marks ι)) = pair
        apply Prod.ext
        · rfl
        · funext i
          exact Fin.elim0 i
      measurable_toFun := measurable_id.prodMk measurable_const
      measurable_invFun := measurable_fst
    }
  | n + 1 =>
      ((flatten Ω ι n).prodCongr (MeasurableEquiv.refl (Marks ι))).trans
        (MeasurableEquiv.prodAssoc.trans
          ((MeasurableEquiv.refl Ω).prodCongr (splitLast ι n).symm))

theorem flatten_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval) (n : ℕ) :
    MeasurePreserving (flatten Ω ι n) (law μ p n) (μ.prod (vectorLaw ι p n)) := by
  induction n with
  | zero =>
    refine ⟨(flatten Ω ι 0).measurable, ?_⟩
    rw [vectorLaw, Measure.infinitePi_eq_pi,
      Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i), Measure.prod_dirac]
    rfl
  | succ n ih =>
    have hA := ih.prod (MeasurePreserving.id (QueueInput.routingInputLaw ι p))
    have hB := measurePreserving_prodAssoc μ (vectorLaw ι p n) (QueueInput.routingInputLaw ι p)
    have hC := (MeasurePreserving.id μ).prod ((splitLast_preserving (ι := ι) p n).symm (splitLast ι n))
    exact hC.comp (hB.comp hA)

/-- The same adaptive transformation on the original finite array of
routing sequences, with the upstream source retained as a coordinate. -/
def flatTransform (offset : (k : ℕ) → History Ω ι k → ι → ℤ) (n : ℕ) :
    Ω × (Fin n → Marks ι) → Ω × (Fin n → Marks ι) :=
  flatten Ω ι n ∘ transform offset n ∘ (flatten Ω ι n).symm

theorem flatTransform_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (p : unitInterval)
    (offset : (k : ℕ) → History Ω ι k → ι → ℤ)
    (hOffset : ∀ k v, Measurable (fun history => offset k history v)) (n : ℕ) :
    MeasurePreserving (flatTransform offset n) (μ.prod (vectorLaw ι p n)) (μ.prod (vectorLaw ι p n)) := by
  exact (flatten_preserving μ p n).comp ((transform_preserving μ p offset hOffset n).comp
    ((flatten_preserving μ p n).symm (flatten Ω ι n)))
end ButterflyQueues.NestedRoutingCoordinates
