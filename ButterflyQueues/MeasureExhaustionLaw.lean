module
public import ButterflyQueues.LCFSSourceFuture
public import Mathlib.MeasureTheory.Constructions.Projective

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
noncomputable section

namespace ButterflyQueues.MeasureExhaustionLaw
variable {E : Type*} [MeasurableSpace E]

def restriction (sets : ℕ → Set E) (n : ℕ) (μ : Measure E) : Measure E := μ.restrict (sets n)

theorem measurable_restriction (sets : ℕ → Set E) (hSets : ∀ n, MeasurableSet (sets n)) (n : ℕ) :
    Measurable (restriction sets n) := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simpa only [restriction, Measure.restrict_apply hEvents] using
    Measure.measurable_coe (hEvents.inter (hSets n))

def encode (sets : ℕ → Set E) (μ : Measure E) (n : ℕ) : Measure E := restriction sets n μ

theorem measurable_encode (sets : ℕ → Set E) (hSets : ∀ n, MeasurableSet (sets n)) :
    Measurable (encode sets) := measurable_pi_iff.mpr (measurable_restriction sets hSets)

def recover (sets : ℕ → Set E) (array : ℕ → Measure E) : Measure E :=
  Measure.sum (fun n => (array n).restrict (disjointed sets n))

theorem measurable_recover (sets : ℕ → Set E) (hSets : ∀ n, MeasurableSet (sets n)) :
    Measurable (recover sets) := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simp only [recover, Measure.sum_apply _ hEvents, Measure.restrict_apply hEvents]
  exact Measurable.tsum (fun n =>
    (Measure.measurable_coe (hEvents.inter (MeasurableSet.disjointed hSets n))).comp (measurable_pi_apply n))

theorem recover_encode (sets : ℕ → Set E) (hSets : ∀ n, MeasurableSet (sets n))
    (hCover : (⋃ n, sets n) = Set.univ) (μ : Measure E) : recover sets (encode sets μ) = μ := by
  have hTerms : (fun n => ((μ.restrict (sets n)).restrict (disjointed sets n))) =
      fun n => μ.restrict (disjointed sets n) := by
    funext n
    rw [Measure.restrict_restrict (MeasurableSet.disjointed hSets n),
      Set.inter_eq_left.mpr (disjointed_le sets n)]
  change Measure.sum (fun n => ((μ.restrict (sets n)).restrict (disjointed sets n))) = μ
  rw [hTerms, ← Measure.restrict_iUnion (disjoint_disjointed sets) (MeasurableSet.disjointed hSets),
    show (⋃ n, disjointed sets n) = Set.univ from (iSup_disjointed sets).trans hCover,
    Measure.restrict_univ]

/-- Laws of arbitrary measures are determined by their restrictions to
an increasing measurable exhaustion. No finiteness of the sampled measures
is required; only the laws being compared must be finite. -/
theorem eq_of_restriction_laws (sets : ℕ → Set E) (hSets : ∀ n, MeasurableSet (sets n))
    (hMono : Monotone sets) (hCover : (⋃ n, sets n) = Set.univ)
    (P Q : Measure (Measure E)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hLaw : ∀ n, P.map (restriction sets n) = Q.map (restriction sets n)) : P = Q := by
  classical
  let A := P.map (encode sets)
  let B := Q.map (encode sets)
  have : IsFiniteMeasure A := by unfold A; infer_instance
  have : IsFiniteMeasure B := by unfold B; infer_instance
  have hProjection : ∀ I : Finset ℕ, B.map I.restrict = A.map I.restrict := by
    intro I
    let N := I.sup id
    let T : Measure E → (I → Measure E) := fun μ i => restriction sets i.val μ
    have hT : Measurable T := measurable_pi_iff.mpr (fun i => measurable_restriction sets hSets i.val)
    have hI : Measurable (I.restrict : (ℕ → Measure E) → I → Measure E) :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
    have hComp : I.restrict ∘ encode sets = T ∘ restriction sets N := by
      funext μ i
      change μ.restrict (sets i.val) = (μ.restrict (sets N)).restrict (sets i.val)
      have hSub : sets i.val ⊆ sets N := hMono (Finset.le_sup (f := id) i.property)
      rw [Measure.restrict_restrict (hSets i.val), Set.inter_eq_left.mpr hSub]
    have hMap (R : Measure (Measure E)) :
        (R.map (encode sets)).map I.restrict = (R.map (restriction sets N)).map T := by
      rw [Measure.map_map hI (measurable_encode sets hSets),
        Measure.map_map hT (measurable_restriction sets hSets N), hComp]
    exact (hMap Q).trans ((congrArg (fun law => law.map T) (hLaw N).symm).trans (hMap P).symm)
  have hAB : A = B := IsProjectiveLimit.unique
    (P := fun I : Finset ℕ => A.map I.restrict) (fun _ => rfl) hProjection
  have hRecover (R : Measure (Measure E)) :
      (R.map (encode sets)).map (recover sets) = R := by
    rw [Measure.map_map (measurable_recover sets hSets) (measurable_encode sets hSets)]
    have hId : recover sets ∘ encode sets = id := funext (recover_encode sets hSets hCover)
    rw [hId, Measure.map_id]
  calc
    P = A.map (recover sets) := (hRecover P).symm
    _ = B.map (recover sets) := congrArg (fun law => law.map (recover sets)) hAB
    _ = Q := hRecover Q

end ButterflyQueues.MeasureExhaustionLaw
