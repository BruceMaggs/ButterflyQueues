module
public import ButterflyQueues.LCFSParsedPacketAgreement

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSConcreteMoment
open LCFSAssemblyPermutation LCFSTraceAssembly LCFSTraceCovariance

def trunc (n : ℕ) (value : Trace) : ℝ≥0∞ := (min value.1 n : ℕ)
def moment (ν : Measure Trace) (n : ℕ) : ℝ≥0∞ := ∫⁻ value, trunc n value ∂ν

theorem measurable_trunc (n : ℕ) : Measurable (trunc n) :=
  (measurable_of_countable (fun k : ℕ => ((min k n : ℕ) : ℝ≥0∞))).comp measurable_fst

theorem poisson_sum {E : Type*} [MeasurableSpace E] (rate : ℝ≥0) (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ sample : ℕ × (ℕ → E), ∑ i : Fin sample.1, f (sample.2 i) ∂PoissonCloud.law rate μ) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x, f x ∂μ := by
  have : IsProbabilityMeasure (PoissonCloud.law rate μ) := by unfold PoissonCloud.law; infer_instance
  have h := PoissonCloudMecke.mecke rate μ (fun pair => f pair.1) (hf.comp measurable_fst)
  simpa only [PoissonCloudMecke.selectedSum, lintegral_const, measure_univ, mul_one] using h

theorem encoded_count (sample : ℕ × (ℕ → unitInterval × Trace)) :
    (assemble (PoissonPattern.encode sample)).1 = 1 + ∑ i : Fin sample.1, (sample.2 i).2.1 := by
  change total (vectorN (PoissonPattern.encode sample).length (PoissonPattern.encode sample)) = _
  rw [PoissonPatternRemoval.encode_length]
  simp [total, vectorN, PoissonPattern.encode, PoissonPattern.takeMarks, PoissonPattern.vectorList]

theorem min_parent_le {k : ℕ} (counts : Fin k → ℕ) (n : ℕ) :
    min (1 + ∑ i, counts i) (n + 1) ≤ 1 + ∑ i, min (counts i) n := by
  classical
  by_cases h : ∀ i, counts i ≤ n
  · simp_rw [min_eq_left (h _)]
    exact min_le_left _ _
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hSum : min (counts i) n ≤ ∑ j : Fin k, min (counts j) n :=
      Finset.single_le_sum (f := fun j : Fin k => min (counts j) n)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [min_eq_right hi.le] at hSum
    exact (min_le_right _ _).trans (by omega)

theorem moment_succ_le (rate : ℝ≥0) (ν : Measure Trace) [IsProbabilityMeasure ν]
    (hFixed : ν = branch rate ν) (n : ℕ) :
    moment ν (n + 1) ≤ 1 + ENNReal.ofReal (rate : ℝ) * moment ν n := by
  let μ := (volume : Measure unitInterval).prod ν
  have : IsProbabilityMeasure (PoissonCloud.law rate μ) := by unfold PoissonCloud.law μ; infer_instance
  have hF : Measurable (fun mark : unitInterval × Trace => trunc n mark.2) :=
    (measurable_trunc n).comp measurable_snd
  have hWhole : Measurable (fun children : LCFSTraceAssembly.Children => trunc (n + 1) (assemble children)) :=
    (measurable_trunc (n + 1)).comp measurable_assemble
  have hMarginal : (∫⁻ mark : unitInterval × Trace, trunc n mark.2 ∂μ) = moment ν n := by
    rw [lintegral_prod _ hF.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one, moment]
  change (∫⁻ value, trunc (n + 1) value ∂ν) ≤ _
  conv_lhs =>
    rw [hFixed, branch, lintegral_map (measurable_trunc _) measurable_assemble,
      ← PoissonPattern.encoded_cloud_law rate μ, lintegral_map hWhole PoissonPattern.measurable_encode]
  calc
    _ ≤ ∫⁻ sample : ℕ × (ℕ → unitInterval × Trace),
        (1 + ∑ i : Fin sample.1, trunc n (sample.2 i).2) ∂PoissonCloud.law rate μ := by
      apply lintegral_mono
      intro sample
      change ((min (assemble (PoissonPattern.encode sample)).1 (n + 1) : ℕ) : ℝ≥0∞) ≤ _
      rw [encoded_count]
      simp only [trunc]
      exact_mod_cast min_parent_le (fun i : Fin sample.1 => (sample.2 i).2.1) n
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        poisson_sum rate μ _ hF, hMarginal]

theorem bound_balance {rate : ℝ≥0} (hRate : (rate : ℝ) < 1) :
    1 + ENNReal.ofReal (rate : ℝ) * ENNReal.ofReal (1 / (1 - (rate : ℝ))) =
      ENNReal.ofReal (1 / (1 - (rate : ℝ))) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem moment_le_bound (rate : ℝ≥0) (hRate : (rate : ℝ) < 1)
    (ν : Measure Trace) [IsProbabilityMeasure ν] (hFixed : ν = branch rate ν) (n : ℕ) :
    moment ν n ≤ ENNReal.ofReal (1 / (1 - (rate : ℝ))) := by
  induction n with
  | zero => simp [moment, trunc]
  | succ n ih =>
    calc
      _ ≤ 1 + ENNReal.ofReal (rate : ℝ) * moment ν n := moment_succ_le rate ν hFixed n
      _ ≤ 1 + ENNReal.ofReal (rate : ℝ) * ENNReal.ofReal (1 / (1 - (rate : ℝ))) := by gcongr
      _ = _ := bound_balance hRate

theorem count_lintegral_le (rate : ℝ≥0) (hRate : (rate : ℝ) < 1)
    (ν : Measure Trace) [IsProbabilityMeasure ν] (hFixed : ν = branch rate ν) :
    (∫⁻ value : Trace, (value.1 : ℝ≥0∞) ∂ν) ≤ ENNReal.ofReal (1 / (1 - (rate : ℝ))) := by
  have hMono : Monotone (fun n => trunc n) := by
    intro i j hij value
    simp only [trunc]
    exact_mod_cast min_le_min_left value.1 hij
  have hSup (value : Trace) : (⨆ n : ℕ, trunc n value) = (value.1 : ℝ≥0∞) := by
    apply le_antisymm
    · exact iSup_le (fun n => by change ((min value.1 n : ℕ) : ℝ≥0∞) ≤ _; exact_mod_cast min_le_left value.1 n)
    · exact le_iSup_of_le value.1 (by simp [trunc])
  calc
    _ = ∫⁻ value, ⨆ n : ℕ, trunc n value ∂ν := lintegral_congr (fun value => (hSup value).symm)
    _ = ⨆ n : ℕ, moment ν n := lintegral_iSup measurable_trunc hMono
    _ ≤ _ := iSup_le (fun n => moment_le_bound rate hRate ν hFixed n)

theorem count_integrable (rate : ℝ≥0) (hRate : (rate : ℝ) < 1)
    (ν : Measure Trace) [IsProbabilityMeasure ν] (hFixed : ν = branch rate ν) :
    Integrable (fun value : Trace => (value.1 : ℝ)) ν := by
  have hm : Measurable (fun value : Trace => (value.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun value : Trace => Nat.cast_nonneg value.1))).2 ?_⟩
  simp only [ENNReal.ofReal_natCast]
  exact lt_of_le_of_lt (count_lintegral_le rate hRate ν hFixed) ENNReal.ofReal_lt_top

theorem concrete_count_integrable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable (fun value : Trace => (value.1 : ℝ)) (concreteLaw (rate : ℝ)) := by
  have := concreteLaw_probability hr
  exact count_integrable rate hRate _ (concreteLaw_fixed_point hr hRate)

theorem count_lintegral_balance (rate : ℝ≥0) (ν : Measure Trace) [IsProbabilityMeasure ν]
    (hFixed : ν = branch rate ν) :
    (∫⁻ value : Trace, (value.1 : ℝ≥0∞) ∂ν) =
      1 + ENNReal.ofReal (rate : ℝ) * ∫⁻ value : Trace, (value.1 : ℝ≥0∞) ∂ν := by
  let μ := (volume : Measure unitInterval).prod ν
  have : IsProbabilityMeasure (PoissonCloud.law rate μ) := by unfold PoissonCloud.law μ; infer_instance
  have hCount : Measurable (fun value : Trace => (value.1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_fst
  have hF : Measurable (fun mark : unitInterval × Trace => (mark.2.1 : ℝ≥0∞)) := hCount.comp measurable_snd
  have hWhole : Measurable (fun children : LCFSTraceAssembly.Children => ((assemble children).1 : ℝ≥0∞)) :=
    hCount.comp measurable_assemble
  have hMarginal : (∫⁻ mark : unitInterval × Trace, (mark.2.1 : ℝ≥0∞) ∂μ) =
      ∫⁻ value : Trace, (value.1 : ℝ≥0∞) ∂ν := by
    rw [lintegral_prod _ hF.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  conv_lhs =>
    rw [hFixed, branch, lintegral_map hCount measurable_assemble,
      ← PoissonPattern.encoded_cloud_law rate μ, lintegral_map hWhole PoissonPattern.measurable_encode]
  simp_rw [encoded_count, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    poisson_sum rate μ _ hF, hMarginal]

theorem count_mean (rate : ℝ≥0) (hRate : (rate : ℝ) < 1)
    (ν : Measure Trace) [IsProbabilityMeasure ν] (hFixed : ν = branch rate ν) :
    (∫ value : Trace, (value.1 : ℝ) ∂ν) = 1 / (1 - (rate : ℝ)) := by
  have hInt := count_integrable rate hRate ν hFixed
  have hNonneg : 0 ≤ ∫ value : Trace, (value.1 : ℝ) ∂ν :=
    integral_nonneg (fun value => Nat.cast_nonneg value.1)
  have hOfReal : ENNReal.ofReal (∫ value : Trace, (value.1 : ℝ) ∂ν) =
      ∫⁻ value : Trace, (value.1 : ℝ≥0∞) ∂ν := by
    simpa only [ENNReal.ofReal_natCast] using ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall (fun value : Trace => Nat.cast_nonneg value.1))
  have hBalance := count_lintegral_balance rate ν hFixed
  rw [← hOfReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (NNReal.coe_nonneg rate) hNonneg)] at hBalance
  have hRight : 0 ≤ 1 + (rate : ℝ) * ∫ value : Trace, (value.1 : ℝ) ∂ν := by positivity
  have hReal := congrArg ENNReal.toReal hBalance
  rw [ENNReal.toReal_ofReal hNonneg, ENNReal.toReal_ofReal hRight] at hReal
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hRate))).mpr
  nlinarith

/-- Exact finite mean of the actual source-driven busy-period duration. -/
theorem concrete_count_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ value : Trace, (value.1 : ℝ) ∂concreteLaw (rate : ℝ)) = 1 / (1 - (rate : ℝ)) := by
  have := concreteLaw_probability hr
  exact count_mean rate hRate _ (concreteLaw_fixed_point hr hRate)

end ButterflyQueues.LCFSConcreteMoment
