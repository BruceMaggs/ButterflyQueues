module
public import ButterflyQueues.RandomMarkedCount
public import ButterflyQueues.IndependentGroups
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.DisjointMarkedBlocks
variable {J E : Type*} [Fintype J] [MeasurableSpace E]

theorem fixed_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (S : J → Finset ℤ) (hDisjoint : Pairwise (fun j k => Disjoint (S j) (S k)))
    (f : J → E → ℂ) (hf : ∀ j, Measurable (f j)) :
    (∫ marks : ℤ → E, ∏ j, RandomMarkedCount.product (f j) (S j, marks)
      ∂Measure.infinitePi (fun _ : ℤ => μ)) = ∏ j, (∫ x, f j x ∂μ) ^ (S j).card := by
  have hIID : iIndepFun (fun i : ℤ => fun marks : ℤ → E => marks i)
      (Measure.infinitePi (fun _ : ℤ => μ)) :=
    iIndepFun_infinitePi (fun _ : ℤ => (measurable_id : Measurable (id : E → E)))
  have hInd := IndependentGroups.grouped
    hIID
    (fun i : ℤ => (measurable_pi_apply i : Measurable (fun marks : ℤ → E => marks i))) S hDisjoint
    (fun j marks => ∏ i : S j, f j (marks i))
    (fun j => Finset.measurable_prod _ (fun i _ => (hf j).comp (measurable_pi_apply i)))
  have hProd (j : J) (marks : ℤ → E) :
      (∏ i : S j, f j (marks i)) = RandomMarkedCount.product (f j) (S j, marks) :=
    (S j).prod_coe_sort (fun i : ℤ => f j (marks i))
  simp_rw [hProd] at hInd
  have hFactor := hInd.integral_fun_prod_comp
    (fun j => ((RandomMarkedCount.measurable_product (hf j)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable)
    (fun _ => aestronglyMeasurable_id)
  simp only [id_eq] at hFactor
  rw [hFactor]
  apply Finset.prod_congr rfl
  intro j hj
  exact RandomMarkedCount.fixed_integral μ (hf j) (S j)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Independent marks on disjoint, path-selected arrival blocks yield
the full multivariate Poisson generating functional. Independence of the
source block counts, rather than uniform arrival locations, is sufficient. -/
theorem generating_functional (μ : Measure E) [IsProbabilityMeasure μ]
    (S : Ω → J → Finset ℤ) (hS : ∀ j, Measurable (fun ω => S ω j))
    (hDisjoint : ∀ ω, Pairwise (fun j k => Disjoint (S ω j) (S ω k)))
    (rates : J → ℝ≥0) (hCountMeas : ∀ j, Measurable (fun ω => (S ω j).card))
    (hCountIndep : iIndepFun (fun j ω => (S ω j).card) P)
    (hCountLaw : ∀ j, HasLaw (fun ω => (S ω j).card) (poissonMeasure (rates j)) P)
    (f : J → E → ℂ) (hf : ∀ j, Measurable (f j)) (hBound : ∀ j x, ‖f j x‖ ≤ 1) :
    (∫ pair : Ω × (ℤ → E), ∏ j, RandomMarkedCount.product (f j) (S pair.1 j, pair.2)
      ∂P.prod (Measure.infinitePi (fun _ : ℤ => μ))) =
      ∏ j, Complex.exp ((rates j : ℂ) * ((∫ x, f j x ∂μ) - 1)) := by
  have hm (j : J) : Measurable (fun pair : Ω × (ℤ → E) =>
      RandomMarkedCount.product (f j) (S pair.1 j, pair.2)) :=
    (RandomMarkedCount.measurable_product (hf j)).comp
      (((hS j).comp measurable_fst).prodMk measurable_snd)
  have hn (j : J) (pair : Ω × (ℤ → E)) :
      ‖RandomMarkedCount.product (f j) (S pair.1 j, pair.2)‖ ≤ 1 := by
    unfold RandomMarkedCount.product
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hBound j _)
  have hInt : Integrable (fun pair : Ω × (ℤ → E) =>
      ∏ j, RandomMarkedCount.product (f j) (S pair.1 j, pair.2))
      (P.prod (Measure.infinitePi (fun _ : ℤ => μ))) := (integrable_const (1 : ℝ)
    (μ := P.prod (Measure.infinitePi (fun _ : ℤ => μ)))).mono'
      (Finset.measurable_prod _ (fun j _ => hm j)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun pair => by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hn j pair)))
  rw [integral_prod _ hInt]
  simp_rw [fixed_integral μ _ (hDisjoint _) f hf]
  rw [hCountIndep.integral_fun_prod_comp (fun j => (hCountMeas j).aemeasurable)
    (fun j => (measurable_of_countable (fun n : ℕ => (∫ x, f j x ∂μ) ^ n)).aestronglyMeasurable)]
  apply Finset.prod_congr rfl
  intro j hj
  exact ((hCountLaw j).integral_comp
    (measurable_of_countable (fun n : ℕ => (∫ x, f j x ∂μ) ^ n)).aestronglyMeasurable).trans
      (PoissonCloudComplex.poisson_power_integral (rates j) _)
end ButterflyQueues.DisjointMarkedBlocks
