module
public import ButterflyQueues.PoissonMinimum

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonGeneralKernel
open PoissonPattern PoissonFirstKernel PoissonMinimum
local instance : Inhabited unitInterval := ⟨0⟩

theorem iid_ae_injective (μ : Measure unitInterval) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => μ), Function.Injective marks := by
  have hDiagonal : (μ.prod μ) {pair : unitInterval × unitInterval | pair.1 = pair.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hAvoid : ∀ᵐ pair : unitInterval × unitInterval ∂μ.prod μ, pair.1 ≠ pair.2 := by
    rw [ae_iff]
    simpa only [not_not] using hDiagonal
  have hPair (i j : ℕ) (hij : i ≠ j) :
      ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => μ), marks i ≠ marks j := by
    have hp : MeasurePreserving (fun marks : ℕ → unitInterval => (marks i, marks j))
        (Measure.infinitePi (fun _ : ℕ => μ)) (μ.prod μ) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), Measure.infinitePi_map_eval_prod hij⟩
    exact hp.quasiMeasurePreserving.ae hAvoid
  have hAll : ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∀ i j : ℕ, i ≠ j → marks i ≠ marks j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hij))
    · exact (hPair i j hij).mono (fun _ h _ => h)
  filter_upwards [hAll] with marks hm
  intro i j he
  by_contra hNe
  exact hm i j hNe he

/-- Chronological minimum and remaining-pattern law for an arbitrary
atomless probability mark law on the service interval. -/
theorem chronological_first_kernel (rate : ℝ≥0) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (F : unitInterval × List unitInterval → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, firstObservation F sample ∂PoissonCloud.law rate μ) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * μ.real (Set.Iic x))) *
          ∫⁻ list, F (x, list) ∂law rate (μ.restrict (Set.Ioi x)) ∂μ := by
  have hInjective : ∀ᵐ sample ∂PoissonCloud.law rate μ, Function.Injective sample.2 :=
    (measurePreserving_snd (μ := poissonMeasure rate)
      (ν := Measure.infinitePi (fun _ : ℕ => μ))).quasiMeasurePreserving.ae (iid_ae_injective μ)
  calc
    _ = ∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample ∂PoissonCloud.law rate μ := by
      apply lintegral_congr_ae
      filter_upwards [hInjective] with sample hi
      exact (selectedSum_eq_firstObservation F sample hi).symm
    _ = ENNReal.ofReal (rate : ℝ) * ∫⁻ x, ∫⁻ sample, minTest F (x, sample) ∂PoissonCloud.law rate μ ∂μ :=
      PoissonCloudMecke.mecke rate μ (minTest F) (measurable_minTest hF)
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro x
      let G : List unitInterval → ℝ≥0∞ := (inside (Set.Ioi x)).indicator (fun list => F (x, list))
      have hG : Measurable G := (hF.comp (measurable_const.prodMk measurable_id)).indicator
        (measurableSet_inside measurableSet_Ioi)
      change (∫⁻ sample : Cloud, restrictedTest F (x, encode sample) ∂PoissonCloud.law rate μ) = _
      simp_rw [restrictedTest_apply]
      calc
        (∫⁻ sample : Cloud, G (encode sample) ∂PoissonCloud.law rate μ) =
            ∫⁻ list, G list ∂law rate μ := by
          rw [← encoded_cloud_law rate μ, lintegral_map hG measurable_encode]
        _ = ∫⁻ list, F (x, list) ∂(law rate μ).restrict (inside (Set.Ioi x)) :=
          lintegral_indicator (measurableSet_inside measurableSet_Ioi) _
        _ = _ := by
          rw [restrict_inside rate μ measurableSet_Ioi, lintegral_smul_measure, Set.compl_Ioi]
          rfl

end ButterflyQueues.PoissonGeneralKernel
