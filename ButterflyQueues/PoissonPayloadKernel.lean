module
public import ButterflyQueues.PoissonGeneralKernel
public import ButterflyQueues.PoissonPatternNormalize

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonPayloadKernel
open PoissonPattern
variable {P : Type*} [MeasurableSpace P] [Inhabited P]
local instance : Inhabited unitInterval := ⟨0⟩

abbrev Mark (P : Type*) := unitInterval × P
abbrev Cloud (P : Type*) := ℕ × (ℕ → Mark P)

def later (x : Mark P) : Set (Mark P) := {y | x.1 < y.1}

theorem measurableSet_later (x : Mark P) : MeasurableSet (later x) :=
  measurableSet_lt measurable_const measurable_fst

def above : Set (Mark P × List (Mark P)) := {pair | pair.2 ∈ inside (later pair.1)}

theorem measurableSet_above : MeasurableSet (above : Set (Mark P × List (Mark P))) := by
  change MeasurableSet {pair : Mark P × List (Mark P) |
    ∀ k : ℕ, k < pair.2.length → pair.1.1 < (pair.2[k]?.getD default).1}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  convert (measurableSet_lt (measurable_const : Measurable (fun _ : Mark P × List (Mark P) => k))
    (FiniteListSpace.measurable_length.comp measurable_snd)).compl.union
      (measurableSet_lt measurable_fst.fst
        (((FiniteListSpace.measurable_getD k).comp measurable_snd).fst)) using 1
  ext pair
  exact imp_iff_not_or

def minTest (F : Mark P × List (Mark P) → ℝ≥0∞) (pair : Mark P × Cloud P) : ℝ≥0∞ :=
  above.indicator F (pair.1, encode pair.2)

theorem measurable_minTest {F : Mark P × List (Mark P) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (minTest F) :=
  (hF.indicator measurableSet_above).comp
    (measurable_fst.prodMk (measurable_encode.comp measurable_snd))

theorem minTest_apply (F : Mark P × List (Mark P) → ℝ≥0∞) (x : Mark P) (sample : Cloud P) :
    minTest F (x, sample) =
      (inside (later x)).indicator (fun list => F (x, list)) (encode sample) := rfl

/-- Selected first-event/remainder kernel with the full payload retained.
Only the time coordinate determines which mark occurs first. -/
theorem selected_first_kernel (rate : ℝ≥0) (μ : Measure (Mark P)) [IsProbabilityMeasure μ]
    (F : Mark P × List (Mark P) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample ∂PoissonCloud.law rate μ) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * μ.real (later x)ᶜ)) *
          ∫⁻ list, F (x, list) ∂law rate (μ.restrict (later x)) ∂μ := by
  rw [PoissonCloudMecke.mecke rate μ (minTest F) (measurable_minTest hF)]
  congr 1
  apply lintegral_congr
  intro x
  let G : List (Mark P) → ℝ≥0∞ := (inside (later x)).indicator (fun list => F (x, list))
  have hG : Measurable G := (hF.comp (measurable_const.prodMk measurable_id)).indicator
    (measurableSet_inside (measurableSet_later x))
  simp_rw [minTest_apply]
  calc
    (∫⁻ sample : Cloud P, G (encode sample) ∂PoissonCloud.law rate μ) =
        ∫⁻ list, G list ∂law rate μ := by
      rw [← encoded_cloud_law rate μ, lintegral_map hG measurable_encode]
    _ = ∫⁻ list, F (x, list) ∂(law rate μ).restrict (inside (later x)) :=
      lintegral_indicator (measurableSet_inside (measurableSet_later x)) _
    _ = _ := by
      rw [restrict_inside rate μ (measurableSet_later x), lintegral_smul_measure]
      rfl

theorem product_later_complement (ν : Measure P) [IsProbabilityMeasure ν] (x : Mark P) :
    ((volume : Measure unitInterval).prod ν).real (later x)ᶜ = (x.1 : ℝ) := by
  have hSet : (later x)ᶜ = Set.Iic x.1 ×ˢ (Set.univ : Set P) := by
    ext y
    simp [later]
  rw [hSet]
  change (((volume : Measure unitInterval).prod ν) (Set.Iic x.1 ×ˢ Set.univ)).toReal = _
  rw [Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal x.1.property.1]

theorem product_later_restrict (ν : Measure P) [SFinite ν] (x : Mark P) :
    ((volume : Measure unitInterval).prod ν).restrict (later x) =
      ((volume : Measure unitInterval).restrict (Set.Ioi x.1)).prod ν := by
  have hSet : later x = Set.Ioi x.1 ×ˢ (Set.univ : Set P) := by
    ext y
    simp [later]
  rw [hSet, ← Measure.prod_restrict, Measure.restrict_univ]

theorem remaining_pattern_reweight (rate : ℝ≥0) (ν : Measure P) [IsProbabilityMeasure ν]
    (x : Mark P) :
    law rate (((volume : Measure unitInterval).restrict (Set.Ioi x.1)).prod ν) =
      ENNReal.ofReal (Real.exp ((rate : ℝ) * (x.1 : ℝ))) •
        (law rate ((volume : Measure unitInterval).prod ν)).restrict (inside (later x)) := by
  have h := restrict_inside rate ((volume : Measure unitInterval).prod ν) (measurableSet_later x)
  rw [product_later_complement, product_later_restrict] at h
  have hProduct : ENNReal.ofReal (Real.exp ((rate : ℝ) * (x.1 : ℝ))) *
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x.1 : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show (rate : ℝ) * (x.1 : ℝ) + -(rate : ℝ) * (x.1 : ℝ) = 0 by ring,
      Real.exp_zero, ENNReal.ofReal_one]
  have hScaled := congrArg (fun m : Measure (List (Mark P)) =>
    ENNReal.ofReal (Real.exp ((rate : ℝ) * (x.1 : ℝ))) • m) h
  rw [smul_smul, hProduct, one_smul] at hScaled
  exact hScaled.symm

def resumeIntegral (rate : ℝ≥0) (ν : Measure P)
    (F : Mark P × List (Mark P) → ℝ≥0∞) (x : Mark P) : ℝ≥0∞ :=
  ∫⁻ list, F (x, list) ∂law rate (((volume : Measure unitInterval).restrict (Set.Ioi x.1)).prod ν)

theorem measurable_resumeIntegral (rate : ℝ≥0) (ν : Measure P) [IsProbabilityMeasure ν]
    {F : Mark P × List (Mark P) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (resumeIntegral rate ν F) := by
  have : IsProbabilityMeasure (law rate ((volume : Measure unitInterval).prod ν)) :=
    PoissonPatternNormalize.law_probability_all _ _
  have hInner : Measurable (fun x : Mark P => ∫⁻ list, above.indicator F (x, list)
      ∂law rate ((volume : Measure unitInterval).prod ν)) :=
    (hF.indicator measurableSet_above).lintegral_prod_right'
  have hFactor : Measurable (fun x : Mark P => ENNReal.ofReal (Real.exp ((rate : ℝ) * (x.1 : ℝ)))) :=
    ((measurable_subtypeVal.comp measurable_fst).const_mul (rate : ℝ)).exp.ennreal_ofReal
  have hFormula : resumeIntegral rate ν F = fun x : Mark P =>
      ENNReal.ofReal (Real.exp ((rate : ℝ) * (x.1 : ℝ))) * ∫⁻ list,
        above.indicator F (x, list) ∂law rate ((volume : Measure unitInterval).prod ν) := by
    funext x
    rw [resumeIntegral, remaining_pattern_reweight, lintegral_smul_measure]
    congr 1
    rw [← lintegral_indicator (measurableSet_inside (measurableSet_later x))]
    rfl
  rw [hFormula]
  exact hFactor.mul hInner

/-- Uniform service-time marks and independent arbitrary payloads.
The remainder retains all time/payload pairs together. -/
theorem uniform_selected_first_kernel (rate : ℝ≥0) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : Mark P × List (Mark P) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample
      ∂PoissonCloud.law rate ((volume : Measure unitInterval).prod ν)) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ time : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * (time : ℝ))) *
          ∫⁻ payload, ∫⁻ list, F ((time, payload), list)
            ∂law rate (((volume : Measure unitInterval).restrict (Set.Ioi time)).prod ν) ∂ν := by
  rw [selected_first_kernel rate _ F hF]
  simp_rw [product_later_complement, product_later_restrict]
  have hFactor : Measurable (fun x : Mark P => ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x.1 : ℝ)))) :=
    ((measurable_subtypeVal.comp measurable_fst).const_mul (-(rate : ℝ))).exp.ennreal_ofReal
  have hm : Measurable (fun x : Mark P =>
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x.1 : ℝ))) * resumeIntegral rate ν F x) :=
    hFactor.mul (measurable_resumeIntegral rate ν hF)
  change ENNReal.ofReal (rate : ℝ) * (∫⁻ x, ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x.1 : ℝ))) *
    resumeIntegral rate ν F x ∂((volume : Measure unitInterval).prod ν)) = _
  rw [lintegral_prod _ hm.aemeasurable]
  congr 1
  apply lintegral_congr
  intro time
  change (∫⁻ payload, ENNReal.ofReal (Real.exp (-(rate : ℝ) * (time : ℝ))) *
    resumeIntegral rate ν F (time, payload) ∂ν) = _
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

def times (marks : ℕ → Mark P) : ℕ → unitInterval := fun k => (marks k).1

theorem measurable_times : Measurable (times : (ℕ → Mark P) → ℕ → unitInterval) :=
  measurable_pi_iff.mpr (fun k => (measurable_pi_apply k).fst)

theorem remaining_above_iff (n i : ℕ) (hi : i < n) (marks : ℕ → Mark P) (x : Mark P) :
    encode (n - 1, PoissonCloudMecke.remove i marks) ∈ inside (later x) ↔
      ∀ j < n, j ≠ i → x.1 < (marks j).1 := by
  change (fun k : Fin (n - 1) => PoissonCloudMecke.remove i marks k) ∈
    vectorList (n - 1) ⁻¹' inside (later x) ↔ _
  rw [vectorList_preimage_inside]
  simp only [Set.mem_univ_pi, later, Set.mem_ofPred_eq, PoissonCloudMecke.remove]
  constructor
  · intro h j hj hji
    let a := Equiv.swap 0 i j
    have ha : a < n := PoissonMinimum.swap_lt hi hj
    have ha0 : a ≠ 0 := by
      intro hz
      have he : Equiv.swap 0 i j = Equiv.swap 0 i i := by simpa using hz
      exact hji ((Equiv.swap 0 i).injective he)
    have hPos : 0 < a := by omega
    have hk : a - 1 < n - 1 := by omega
    have hStep := h (⟨a - 1, hk⟩ : Fin (n - 1))
    change x.1 < (marks (Equiv.swap 0 i (a - 1 + 1))).1 at hStep
    rw [show a - 1 + 1 = a by omega] at hStep
    simpa only [a, Equiv.swap_apply_self] using hStep
  · intro h k
    have hj : Equiv.swap 0 i (k.val + 1) < n := PoissonMinimum.swap_lt hi (by have := k.isLt; omega)
    have hji : Equiv.swap 0 i (k.val + 1) ≠ i := by
      intro he
      have he' : Equiv.swap 0 i (k.val + 1) = Equiv.swap 0 i 0 := by simpa using he
      have := (Equiv.swap 0 i).injective he'
      omega
    exact h _ hj hji

def firstDatum (sample : Cloud P) : Mark P × List (Mark P) :=
  (sample.2 (PoissonMinimum.minIndex sample.1 (times sample.2)),
    encode (sample.1 - 1,
      PoissonCloudMecke.remove (PoissonMinimum.minIndex sample.1 (times sample.2)) sample.2))

def firstObservation (F : Mark P × List (Mark P) → ℝ≥0∞) (sample : Cloud P) : ℝ≥0∞ :=
  if sample.1 = 0 then 0 else F (firstDatum sample)

theorem selectedSum_eq_firstObservation (F : Mark P × List (Mark P) → ℝ≥0∞)
    (sample : Cloud P) (hi : Function.Injective (times sample.2)) :
    PoissonCloudMecke.selectedSum (minTest F) sample = firstObservation F sample := by
  rcases sample with ⟨n, marks⟩
  by_cases hn : n = 0
  · subst n; simp [PoissonCloudMecke.selectedSum, firstObservation]
  · have hPos : 0 < n := by omega
    let chosen : Fin n := ⟨PoissonMinimum.minIndex n (times marks),
      PoissonMinimum.minIndex_lt n (times marks) hPos⟩
    have hAbove : encode (n - 1, PoissonCloudMecke.remove chosen.val marks) ∈ inside (later (marks chosen)) := by
      apply (remaining_above_iff n chosen.val chosen.isLt marks (marks chosen)).mpr
      intro j hj hNe
      exact PoissonMinimum.minIndex_strict n (times marks) hPos hi j hj hNe
    have hZero (i : Fin n) (hNe : i ≠ chosen) :
        minTest F (marks i, n - 1, PoissonCloudMecke.remove i marks) = 0 := by
      have hNot : encode (n - 1, PoissonCloudMecke.remove i marks) ∉ inside (later (marks i)) := by
        intro h
        have hVal : chosen.val ≠ i.val := by intro he; exact hNe (Fin.ext he.symm)
        have hWrong := (remaining_above_iff n i.val i.isLt marks (marks i)).mp h chosen.val chosen.isLt hVal
        exact not_lt_of_ge (PoissonMinimum.minIndex_le n (times marks) hPos i.val i.isLt) hWrong
      rw [minTest_apply, Set.indicator_of_notMem hNot]
    unfold PoissonCloudMecke.selectedSum
    rw [Finset.sum_eq_single chosen (by intro i _ h; exact hZero i h) (by simp)]
    rw [minTest_apply, Set.indicator_of_mem hAbove]
    simp only [firstObservation, hn, ↓reduceIte, firstDatum]
    rfl

theorem measurable_firstDatum : Measurable (firstDatum : Cloud P → Mark P × List (Mark P)) := by
  have hMin : Measurable (fun pair : ℕ × (ℕ → unitInterval) => PoissonMinimum.minIndex pair.1 pair.2) :=
    measurable_from_prod_countable_right PoissonMinimum.measurable_minIndex
  have hIndex : Measurable (fun sample : Cloud P => PoissonMinimum.minIndex sample.1 (times sample.2)) :=
    hMin.comp (measurable_fst.prodMk (measurable_times.comp measurable_snd))
  have hValue : Measurable (fun sample : Cloud P =>
      sample.2 (PoissonMinimum.minIndex sample.1 (times sample.2))) :=
    FiniteListSpace.measurable_eval (fun sample : Cloud P => sample.2)
      (fun k => (measurable_pi_apply k).comp measurable_snd) _ hIndex
  have hTail : Measurable (fun sample : Cloud P =>
      PoissonCloudMecke.remove (PoissonMinimum.minIndex sample.1 (times sample.2)) sample.2) := by
    apply measurable_pi_iff.mpr
    intro k
    have hCoordinate : Measurable (fun sample : Cloud P =>
        Equiv.swap 0 (PoissonMinimum.minIndex sample.1 (times sample.2)) (k + 1)) :=
      (measurable_of_countable (fun i : ℕ => Equiv.swap 0 i (k + 1))).comp hIndex
    exact FiniteListSpace.measurable_eval (fun sample : Cloud P => sample.2)
      (fun j => (measurable_pi_apply j).comp measurable_snd) _ hCoordinate
  have hCount : Measurable (fun sample : Cloud P => sample.1 - 1) :=
    (measurable_of_countable (fun n : ℕ => n - 1)).comp measurable_fst
  exact hValue.prodMk (measurable_encode.comp (hCount.prodMk hTail))

theorem measurable_firstObservation {F : Mark P × List (Mark P) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (firstObservation F) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const (hF.comp measurable_firstDatum)

theorem iid_ae_time_injective (τ : Measure unitInterval) [IsProbabilityMeasure τ] [NullSingletonClass τ]
    (ν : Measure P) [IsProbabilityMeasure ν] :
    ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => τ.prod ν),
      Function.Injective (times marks) := by
  let μ := τ.prod ν
  have hDiagonal : (τ.prod τ)
      {pair : unitInterval × unitInterval | pair.1 = pair.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hAvoid : ∀ᵐ pair : unitInterval × unitInterval ∂τ.prod τ,
      pair.1 ≠ pair.2 := by
    rw [ae_iff]
    simpa only [not_not] using hDiagonal
  have hTime : MeasurePreserving (Prod.fst : Mark P → unitInterval) μ τ := measurePreserving_fst
  have hPair (i j : ℕ) (hij : i ≠ j) :
      ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => μ), (marks i).1 ≠ (marks j).1 := by
    have hp : MeasurePreserving (fun marks : ℕ → Mark P => (marks i, marks j))
        (Measure.infinitePi (fun _ : ℕ => μ)) (μ.prod μ) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), Measure.infinitePi_map_eval_prod hij⟩
    exact ((hTime.prod hTime).comp hp).quasiMeasurePreserving.ae hAvoid
  have hAll : ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∀ i j : ℕ, i ≠ j → (marks i).1 ≠ (marks j).1 := by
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

theorem ae_time_injective (rate : ℝ≥0) (τ : Measure unitInterval)
    [IsProbabilityMeasure τ] [NullSingletonClass τ] (ν : Measure P) [IsProbabilityMeasure ν] :
    ∀ᵐ sample ∂PoissonCloud.law rate (τ.prod ν),
      Function.Injective (times sample.2) :=
  (measurePreserving_snd (μ := poissonMeasure rate)
    (ν := Measure.infinitePi (fun _ : ℕ => τ.prod ν))).quasiMeasurePreserving.ae
      (iid_ae_time_injective τ ν)

theorem chronological_first_general (rate : ℝ≥0) (τ : Measure unitInterval)
    [IsProbabilityMeasure τ] [NullSingletonClass τ] (ν : Measure P) [IsProbabilityMeasure ν]
    (F : Mark P × List (Mark P) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, firstObservation F sample ∂PoissonCloud.law rate (τ.prod ν)) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * (τ.prod ν).real (later x)ᶜ)) *
          ∫⁻ list, F (x, list) ∂law rate ((τ.prod ν).restrict (later x)) ∂τ.prod ν := by
  calc
    _ = ∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample ∂PoissonCloud.law rate (τ.prod ν) := by
      apply lintegral_congr_ae
      filter_upwards [ae_time_injective rate τ ν] with sample hi
      exact (selectedSum_eq_firstObservation F sample hi).symm
    _ = _ := selected_first_kernel rate (τ.prod ν) F hF

/-- Literal earliest service-time mark with its payload and complete
remaining marked pattern, for arbitrary independent payload laws. -/
theorem chronological_first_kernel (rate : ℝ≥0) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : Mark P × List (Mark P) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, firstObservation F sample
      ∂PoissonCloud.law rate ((volume : Measure unitInterval).prod ν)) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ time : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * (time : ℝ))) *
          ∫⁻ payload, ∫⁻ list, F ((time, payload), list)
            ∂law rate (((volume : Measure unitInterval).restrict (Set.Ioi time)).prod ν) ∂ν := by
  calc
    _ = ∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample
        ∂PoissonCloud.law rate ((volume : Measure unitInterval).prod ν) := by
      apply lintegral_congr_ae
      filter_upwards [ae_time_injective rate (volume : Measure unitInterval) ν] with sample hi
      exact (selectedSum_eq_firstObservation F sample hi).symm
    _ = _ := uniform_selected_first_kernel rate ν F hF

end ButterflyQueues.PoissonPayloadKernel
