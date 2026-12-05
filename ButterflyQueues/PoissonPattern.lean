module
public import ButterflyQueues.PoissonCloudMecke
public import ButterflyQueues.FiniteListSpace
public import Mathlib.Data.List.OfFn

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonPattern
variable {E : Type*} [MeasurableSpace E] [Inhabited E]

def vectorList (n : ℕ) (marks : Fin n → E) : List E := List.ofFn marks

theorem measurable_vectorList (n : ℕ) : Measurable (vectorList (E := E) n) := by
  apply FiniteListSpace.measurable_of_coordinates
  · simpa only [vectorList, List.length_ofFn] using (measurable_const : Measurable (fun _ : Fin n → E => n))
  · intro k
    by_cases hk : k < n
    · simpa only [vectorList, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some] using
        (measurable_pi_apply (⟨k, hk⟩ : Fin n))
    · simpa only [vectorList, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_none] using
        (measurable_const : Measurable (fun _ : Fin n → E => (default : E)))

def takeMarks (n : ℕ) (marks : ℕ → E) : List E := vectorList n (fun i => marks i)
def encode (sample : ℕ × (ℕ → E)) : List E := takeMarks sample.1 sample.2

theorem measurable_prefix (n : ℕ) : Measurable (takeMarks (E := E) n) :=
  (measurable_vectorList n).comp (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val))

theorem measurable_encode : Measurable (encode (E := E)) :=
  measurable_from_prod_countable_right measurable_prefix

def fixedLaw (μ : Measure E) (n : ℕ) : Measure (List E) :=
  (Measure.pi (fun _ : Fin n => μ)).map (vectorList n)

theorem prefix_law (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (takeMarks n) = fixedLaw μ n := by
  have hVector : (Measure.infinitePi (fun _ : ℕ => μ)).map (fun marks : ℕ → E => fun i : Fin n => marks i) =
      Measure.pi (fun _ : Fin n => μ) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  unfold fixedLaw
  rw [← hVector, Measure.map_map (measurable_vectorList n)
    (measurable_pi_iff.mpr (fun i : Fin n => measurable_pi_apply i.val))]
  rfl

/-- Janossy weight for a finite mark measure. Its total mass need not be
one: for Lebesgue measure on a service interval it is the interval length. -/
def weight (rate : ℝ≥0) (μ : Measure E) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(rate : ℝ) * μ.real Set.univ) * (rate : ℝ) ^ n / (n.factorial : ℝ))

def law (rate : ℝ≥0) (μ : Measure E) : Measure (List E) :=
  Measure.sum (fun n : ℕ => weight rate μ n • fixedLaw μ n)

/-- Exact joint law of the Poisson count and all used marks, encoded as
a finite list. Unused iid coordinates have been discarded. -/
theorem encoded_cloud_law (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ] :
    (PoissonCloud.law rate μ).map encode = law rate μ := by
  ext s hs
  rw [Measure.map_apply measurable_encode hs]
  change ((poissonMeasure rate).prod (Measure.infinitePi (fun _ : ℕ => μ))) (encode ⁻¹' s) = _
  rw [Measure.prod_apply (hs.preimage measurable_encode), PoissonCloudMecke.lintegral_poisson,
    law, Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  have hPrefix := congrArg (fun ν : Measure (List E) => ν s) (prefix_law μ n)
  rw [Measure.map_apply (measurable_prefix n) hs] at hPrefix
  simp only [smul_apply, smul_eq_mul, weight, probReal_univ, mul_one]
  rw [← hPrefix]
  rfl

def inside (s : Set E) : Set (List E) :=
  {list | ∀ k : ℕ, k < list.length → list[k]?.getD default ∈ s}

theorem measurableSet_inside {s : Set E} (hs : MeasurableSet s) : MeasurableSet (inside s) := by
  unfold inside
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  convert (measurableSet_lt (measurable_const : Measurable (fun _ : List E => k))
    FiniteListSpace.measurable_length).compl.union
      (hs.preimage (FiniteListSpace.measurable_getD k)) using 1
  ext list
  exact imp_iff_not_or

theorem vectorList_preimage_inside (n : ℕ) (s : Set E) :
    vectorList n ⁻¹' inside s = Set.univ.pi (fun _ : Fin n => s) := by
  ext marks
  simp only [Set.mem_preimage, inside, Set.mem_setOf_eq, vectorList, List.length_ofFn,
    Set.mem_univ_pi]
  constructor
  · intro h i
    simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some] using h i.val i.isLt
  · intro h k hk
    simpa only [List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some] using h (⟨k, hk⟩ : Fin n)

theorem fixedLaw_restrict (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ)
    {s : Set E} (hs : MeasurableSet s) :
    (fixedLaw μ n).restrict (inside s) = fixedLaw (μ.restrict s) n := by
  unfold fixedLaw
  rw [Measure.restrict_map (measurable_vectorList n) (measurableSet_inside hs),
    vectorList_preimage_inside, Measure.restrict_pi_pi]

theorem weight_split (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ)
    {s : Set E} (hs : MeasurableSet s) :
    weight rate μ n = ENNReal.ofReal (Real.exp (-(rate : ℝ) * μ.real sᶜ)) *
      weight rate (μ.restrict s) n := by
  have hMass : μ.real Set.univ = μ.real s + μ.real sᶜ := by
    simp only [measureReal_def, ← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ),
      measure_add_measure_compl hs]
  have hRestrict : (μ.restrict s).real Set.univ = μ.real s := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  have hExp : Real.exp (-(rate : ℝ) * μ.real Set.univ) =
      Real.exp (-(rate : ℝ) * μ.real sᶜ) * Real.exp (-(rate : ℝ) * μ.real s) := by
    rw [← Real.exp_add, hMass]
    congr 1
    ring
  unfold weight
  rw [hRestrict, ← ENNReal.ofReal_mul (by positivity), hExp]
  congr 1
  ring

/-- Avoidance as a full finite-pattern measure identity. Conditioning on
all marks lying in a measurable set preserves the entire remaining
Poisson pattern with restricted mark measure, times the avoidance mass. -/
theorem restrict_inside (rate : ℝ≥0) (μ : Measure E) [IsFiniteMeasure μ]
    {s : Set E} (hs : MeasurableSet s) :
    (law rate μ).restrict (inside s) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * μ.real sᶜ)) • law rate (μ.restrict s) := by
  unfold law
  rw [Measure.restrict_sum _ (measurableSet_inside hs)]
  ext t ht
  rw [Measure.sum_apply _ ht, smul_apply, Measure.sum_apply _ ht, smul_eq_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Measure.restrict_smul, fixedLaw_restrict μ n hs, weight_split rate μ n hs]
  simp only [smul_apply, smul_eq_mul, mul_assoc]

end ButterflyQueues.PoissonPattern
