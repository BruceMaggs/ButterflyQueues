module
public import ButterflyQueues.DisjointMarkedBlocks
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.DisjointMarkedColours
variable {J ι Ω : Type*} [Fintype J] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]

def counts (S : Ω → J → Finset ℤ) (pair : Ω × (ℤ → ι)) (index : J × ι) : ℝ :=
  RandomMarkedCount.counts (S pair.1 index.1, pair.2) index.2

theorem measurable_counts (S : Ω → J → Finset ℤ) (hS : ∀ j, Measurable (fun ω => S ω j)) :
    Measurable (counts (ι := ι) S) := by
  apply measurable_pi_iff.mpr
  intro index
  exact (measurable_pi_apply index.2).comp
    (RandomMarkedCount.measurable_counts.comp
      (((hS index.1).comp measurable_fst).prodMk measurable_snd))

theorem phase_product (S : Ω → J → Finset ℤ) (pair : Ω × (ℤ → ι)) (t : J × ι → ℝ) :
    Complex.exp (((∑ index, counts S pair index * t index : ℝ) : ℂ) * Complex.I) =
      ∏ j, RandomMarkedCount.product (PoissonColourCounts.phase (fun c => t (j, c)))
        (S pair.1 j, pair.2) := by
  rw [Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  simpa only [counts, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum] using
    RandomMarkedCount.phase_product (S pair.1 j, pair.2) (fun c => t (j, c))

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The complete joint colour-count law across independent Poisson
arrival blocks. This includes both independence between ports and
independence between distinct time windows. -/
theorem joint_law (μ : Measure ι) [IsProbabilityMeasure μ]
    (S : Ω → J → Finset ℤ) (hS : ∀ j, Measurable (fun ω => S ω j))
    (hDisjoint : ∀ ω, Pairwise (fun j k => Disjoint (S ω j) (S ω k)))
    (rates : J → ℝ≥0) (hCountMeas : ∀ j, Measurable (fun ω => (S ω j).card))
    (hCountIndep : iIndepFun (fun j ω => (S ω j).card) P)
    (hCountLaw : ∀ j, HasLaw (fun ω => (S ω j).card) (poissonMeasure (rates j)) P) :
    (P.prod (Measure.infinitePi (fun _ : ℤ => μ))).map (counts S) =
      Measure.pi (fun index : J × ι =>
        (poissonMeasure (PoissonColourCounts.colourRate (rates index.1) μ index.2)).map
          (fun n : ℕ => (n : ℝ))) := by
  have : IsProbabilityMeasure ((P.prod (Measure.infinitePi (fun _ : ℤ => μ))).map (counts S)) := inferInstance
  apply charFun_eq_pi_iff.mp
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_counts S hS).aemeasurable (by fun_prop)]
  simp only [PiLp.inner_apply, Real.inner_apply, PiLp.toLp_apply]
  have hEq : (fun pair : Ω × (ℤ → ι) =>
      Complex.exp (((∑ index, counts S pair index * t index : ℝ) : ℂ) * Complex.I)) =
      (fun pair => ∏ j, RandomMarkedCount.product
        (PoissonColourCounts.phase (fun c => t (j, c))) (S pair.1 j, pair.2)) := by
    funext pair
    exact phase_product S pair _
  rw [hEq, DisjointMarkedBlocks.generating_functional μ S hS hDisjoint rates hCountMeas
    hCountIndep hCountLaw _ (fun _ => measurable_of_countable _)
      (fun _ c => (PoissonColourCounts.phase_norm _ c).le)]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j hj
  have h := PoissonColourCounts.count_charFun_factor (rates j) μ
    (WithLp.toLp 2 (fun c => t (j, c)))
  rw [PoissonColourCounts.count_charFun] at h
  exact h
end ButterflyQueues.DisjointMarkedColours
