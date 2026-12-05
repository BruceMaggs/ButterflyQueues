module
public import ButterflyQueues.PoissonColourCounts
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RandomMarkedCount
variable {E : Type*} [MeasurableSpace E]

def product (f : E → ℂ) (pair : Finset ℤ × (ℤ → E)) : ℂ := ∏ i ∈ pair.1, f (pair.2 i)

theorem measurable_product {f : E → ℂ} (hf : Measurable f) : Measurable (product f) := by
  apply measurable_from_prod_countable_right
  intro S
  change Measurable (fun marks : ℤ → E => ∏ i ∈ S, f (marks i))
  exact Finset.measurable_prod _ (fun i _ => hf.comp (measurable_pi_apply i))

theorem fixed_integral (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℂ} (hf : Measurable f) (S : Finset ℤ) :
    (∫ marks : ℤ → E, product f (S, marks) ∂Measure.infinitePi (fun _ : ℤ => μ)) =
      (∫ x, f x ∂μ) ^ S.card := by
  have hInd : iIndepFun (fun i : S => fun marks : ℤ → E => marks i)
      (Measure.infinitePi (fun _ : ℤ => μ)) :=
    (iIndepFun_infinitePi (fun _ : ℤ => (measurable_id : Measurable (id : E → E)))).precomp Subtype.val_injective
  have h := hInd.integral_fun_prod_comp (f := fun _ => f)
    (fun _ => (measurable_pi_apply _).aemeasurable) (fun _ => hf.aestronglyMeasurable)
  have hEval (i : S) :
      (∫ marks : ℤ → E, f (marks i) ∂Measure.infinitePi (fun _ : ℤ => μ)) = ∫ x, f x ∂μ := by
    have hMap := (measurePreserving_eval_infinitePi (fun _ : ℤ => μ) (i : ℤ)).map_eq
    calc
      _ = ∫ x, f x ∂(Measure.infinitePi (fun _ : ℤ => μ)).map (Function.eval (i : ℤ)) :=
        (integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  simp_rw [hEval] at h
  have hProd (marks : ℤ → E) : (∏ i : S, f (marks i)) = ∏ i ∈ S, f (marks i) :=
    S.prod_coe_sort (fun i : ℤ => f (marks i))
  simp_rw [hProd] at h
  simpa only [product, Finset.prod_const, Finset.card_univ, Fintype.card_coe] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Marks selected by a random finite set of arrival identities retain
the Poisson generating functional. The selection may depend on the entire
arrival path; only its Poisson cardinal law and independence of the marks
are used. No uniform-location or stopping-time hypothesis is assumed. -/
theorem generating_functional (μ : Measure E) [IsProbabilityMeasure μ]
    (selection : Ω → Finset ℤ) (hSelection : Measurable selection) (rate : ℝ≥0)
    (hCount : HasLaw (fun ω => (selection ω).card) (poissonMeasure rate) P)
    {f : E → ℂ} (hf : Measurable f) (hBound : ∀ x, ‖f x‖ ≤ 1) :
    (∫ pair : Ω × (ℤ → E), product f (selection pair.1, pair.2)
      ∂P.prod (Measure.infinitePi (fun _ : ℤ => μ))) =
      Complex.exp ((rate : ℂ) * ((∫ x, f x ∂μ) - 1)) := by
  have hm : Measurable (fun pair : Ω × (ℤ → E) => product f (selection pair.1, pair.2)) :=
    (measurable_product hf).comp ((hSelection.comp measurable_fst).prodMk measurable_snd)
  have hNorm (pair : Ω × (ℤ → E)) : ‖product f (selection pair.1, pair.2)‖ ≤ 1 := by
    unfold product
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hBound _)
  have hi := (integrable_const (1 : ℝ) (μ := P.prod (Measure.infinitePi (fun _ : ℤ => μ)))).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall hNorm)
  rw [integral_prod _ hi]
  simp_rw [fixed_integral μ hf]
  have hc := hCount.integral_comp
    (measurable_of_countable (fun n : ℕ => (∫ x, f x ∂μ) ^ n)).aestronglyMeasurable
  exact hc.trans (PoissonCloudComplex.poisson_power_integral rate _)

section Colours
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def counts (pair : Finset ℤ × (ℤ → ι)) (j : ι) : ℝ := by
  classical
  exact ∑ i ∈ pair.1, if pair.2 i = j then 1 else 0

theorem measurable_counts : Measurable (counts (ι := ι)) := by
  classical
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_from_prod_countable_right
  intro S
  change Measurable (fun marks : ℤ → ι => ∑ i ∈ S, if marks i = j then (1 : ℝ) else 0)
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite
    ((measurableSet_singleton j).preimage (measurable_pi_apply i)) measurable_const measurable_const)

theorem phase_product (pair : Finset ℤ × (ℤ → ι)) (t : ι → ℝ) :
    Complex.exp (((∑ j, counts pair j * t j : ℝ) : ℂ) * Complex.I) =
      product (PoissonColourCounts.phase t) pair := by
  classical
  have hSum : (∑ j, counts pair j * t j) = ∑ i ∈ pair.1, t (pair.2 i) := by
    simp only [counts, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [hSum]
  simp only [product, PoissonColourCounts.phase, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum]

/-- Random path-dependent selection of a Poisson number of arrival
identities, followed by independent categorical marking, gives the exact
independent Poisson colour law. The selected arrivals need not have any
particular conditional spatial distribution. -/
theorem counts_joint_law (μ : Measure ι) [IsProbabilityMeasure μ]
    (selection : Ω → Finset ℤ) (hSelection : Measurable selection) (rate : ℝ≥0)
    (hCount : HasLaw (fun ω => (selection ω).card) (poissonMeasure rate) P) :
    (P.prod (Measure.infinitePi (fun _ : ℤ => μ))).map
      (fun pair => counts (selection pair.1, pair.2)) =
      Measure.pi (fun j => (poissonMeasure (PoissonColourCounts.colourRate rate μ j)).map
        (fun n : ℕ => (n : ℝ))) := by
  have hm : Measurable (fun pair : Ω × (ℤ → ι) => counts (selection pair.1, pair.2)) :=
    measurable_counts.comp ((hSelection.comp measurable_fst).prodMk measurable_snd)
  have : IsProbabilityMeasure ((P.prod (Measure.infinitePi (fun _ : ℤ => μ))).map
      (fun pair => counts (selection pair.1, pair.2))) := inferInstance
  apply charFun_eq_pi_iff.mp
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)]
  simp only [PiLp.inner_apply, Real.inner_apply, PiLp.toLp_apply]
  have hEq : (fun pair : Ω × (ℤ → ι) =>
      Complex.exp (((∑ j, counts (selection pair.1, pair.2) j * t j : ℝ) : ℂ) * Complex.I)) =
      (fun pair => product (PoissonColourCounts.phase (fun j => t j)) (selection pair.1, pair.2)) := by
    funext pair
    exact phase_product _ _
  rw [hEq, generating_functional μ selection hSelection rate hCount (measurable_of_countable _)
    (fun j => (PoissonColourCounts.phase_norm _ j).le)]
  have hRef := PoissonColourCounts.count_charFun_factor rate μ t
  rw [PoissonColourCounts.count_charFun] at hRef
  exact hRef
end Colours
end ButterflyQueues.RandomMarkedCount
