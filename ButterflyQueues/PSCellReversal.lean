module
public import ButterflyQueues.PSFlightGeometry
public import Mathlib.MeasureTheory.Measure.Haar.Unique
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PSCellReversal

abbrev Segment (n : ℕ) := ℝ × (Fin (n + 1) → ℝ)

def reverse (n : ℕ) (segment : Segment n) : Segment n :=
  (segment.1, fun i => 1 - segment.2 i + segment.1 / ((n + 1 : ℕ) : ℝ))

def valid (n : ℕ) : Set (Segment n) :=
  {segment | 0 ≤ segment.1 ∧ ∀ i,
    segment.1 / ((n + 1 : ℕ) : ℝ) ≤ segment.2 i ∧ segment.2 i ≤ 1}

theorem measurable_reverse (n : ℕ) : Measurable (reverse n) := by
  exact measurable_fst.prodMk (measurable_pi_iff.mpr (fun i =>
    (measurable_const.sub ((measurable_pi_apply i).comp measurable_snd)).add (measurable_fst.div_const _)))

theorem reverse_involutive (n : ℕ) : Function.Involutive (reverse n) := by
  intro segment
  apply Prod.ext
  · rfl
  · funext i
    change 1 - (1 - segment.2 i + segment.1 / ((n + 1 : ℕ) : ℝ)) +
      segment.1 / ((n + 1 : ℕ) : ℝ) = segment.2 i
    ring

theorem measurableSet_valid (n : ℕ) : MeasurableSet (valid n) := by
  simp only [valid, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter (measurableSet_le measurable_const measurable_fst)
  apply MeasurableSet.iInter
  intro i
  have hEval : Measurable (fun segment : Segment n => segment.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurableSet_le (show Measurable (fun segment : Segment n => segment.1 / ((n + 1 : ℕ) : ℝ)) from
    measurable_fst.div_const _) hEval).inter (measurableSet_le hEval measurable_const)

theorem reverse_valid (n : ℕ) : reverse n ⁻¹' valid n = valid n := by
  ext segment
  change (0 ≤ segment.1 ∧ ∀ i,
    segment.1 / ((n + 1 : ℕ) : ℝ) ≤ 1 - segment.2 i + segment.1 / ((n + 1 : ℕ) : ℝ) ∧
    1 - segment.2 i + segment.1 / ((n + 1 : ℕ) : ℝ) ≤ 1) ↔ _
  constructor
  · rintro ⟨ht, hi⟩
    refine ⟨ht, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hi i
    constructor <;> linarith
  · rintro ⟨ht, hi⟩
    refine ⟨ht, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hi i
    constructor <;> linarith

/-- A reversed PS flight has the same Lebesgue residual measure, for
any clock-duration measure (including the exponential avoidance weight). -/
theorem reverse_preserving (n : ℕ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (reverse n) (μ.prod volume) (μ.prod volume) := by
  have h := (MeasurePreserving.id μ).skew_product
    (g := fun (t : ℝ) (r : Fin (n + 1) → ℝ) => fun i => 1 - r i + t / ((n + 1 : ℕ) : ℝ))
    (show Measurable (fun data : Segment n => fun i => 1 - data.2 i + data.1 / ((n + 1 : ℕ) : ℝ)) from
      (measurable_reverse n).snd)
    (Eventually.of_forall (fun t => by
      have hm := (volume : Measure (Fin (n + 1) → ℝ)).measurePreserving_sub_left
        (fun _ => 1 + t / ((n + 1 : ℕ) : ℝ))
      convert hm.map_eq using 1
      congr 1
      funext r
      funext i
      change 1 - r i + t / ((n + 1 : ℕ) : ℝ) = 1 + t / ((n + 1 : ℕ) : ℝ) - r i
      ring))
  exact h

theorem valid_reverse_preserving (n : ℕ) (μ : Measure ℝ) [SFinite μ] :
    MeasurePreserving (reverse n) ((μ.prod volume).restrict (valid n))
      ((μ.prod volume).restrict (valid n)) := by
  have h := (reverse_preserving n μ).restrict_preimage (measurableSet_valid n)
  rw [reverse_valid] at h
  exact h
end ButterflyQueues.PSCellReversal