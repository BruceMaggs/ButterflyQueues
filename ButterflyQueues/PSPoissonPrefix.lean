module
public import ButterflyQueues.ExponentialOrigin
public import ButterflyQueues.PoissonPattern
public import ButterflyQueues.ExponentialRestart
public import ButterflyQueues.PSClockJacobian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSPoissonPrefix

def jointDensity (m : ℕ) (rate : ℝ) (gaps : Fin m → ℝ) : ENNReal :=
  ∏ i, exponentialPDF rate (gaps i)

theorem measurable_jointDensity (m : ℕ) (rate : ℝ) : Measurable (jointDensity m rate) := by
  unfold jointDensity
  exact Finset.measurable_prod _ (fun i _ =>
    (measurable_exponentialPDFReal rate).ennreal_ofReal.comp (measurable_pi_apply i))

/-- The full joint density of a finite independent exponential input prefix. -/
theorem independent_prefix_density (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    Measure.pi (fun _ : Fin m => expMeasure rate) =
      (volume : Measure (Fin m → ℝ)).withDensity (jointDensity m rate) := by
  letI := isProbabilityMeasure_expMeasure hr
  induction m with
  | zero =>
      have hw : jointDensity 0 rate = fun _ => 1 := by funext x; simp [jointDensity]
      rw [hw]
      change _ = (volume : Measure (Fin 0 → ℝ)).withDensity (1 : (Fin 0 → ℝ) → ENNReal)
      rw [withDensity_one]
      change Measure.pi (fun _ : Fin 0 => expMeasure rate) = Measure.pi (fun _ => volume)
      congr 1
      funext i
      exact Fin.elim0 i
  | succ m ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      let w : ℝ × (Fin m → ℝ) → ENNReal := fun z =>
        exponentialPDF rate z.1 * jointDensity m rate z.2
      have hw : Measurable w :=
        ((measurable_exponentialPDFReal rate).ennreal_ofReal.comp measurable_fst).mul
          ((measurable_jointDensity m rate).comp measurable_snd)
      have he : jointDensity (m + 1) rate = w ∘ e := by
        funext x
        simp [jointDensity, w, e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
          Fin.removeNth, Fin.tail, Fin.prod_univ_succ]
      apply e.measurableEmbedding.map_injective
      have hSource := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => expMeasure rate) 0).map_eq
      have hVolume := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).map_eq
      change (Measure.pi (fun _ : Fin (m + 1) => expMeasure rate)).map e = _
      rw [hSource]
      change (expMeasure rate).prod (Measure.pi (fun _ : Fin m => expMeasure rate)) = _
      rw [ih, he, ExponentialOrigin.map_withDensity_comp _ _ e.measurable _ hw, hVolume]
      change (volume.withDensity (exponentialPDF rate)).prod
        (volume.withDensity (jointDensity m rate)) = _
      exact prod_withDensity (measurable_exponentialPDFReal rate).ennreal_ofReal
        (measurable_jointDensity m rate)

/-- The prefix is taken from the actual infinite independent input source. -/
theorem source_prefix_density (m : ℕ) (rate : ℝ) (hr : 0 < rate) :
    (Measure.infinitePi (fun _ : ℕ => expMeasure rate)).map
      (fun gaps => fun i : Fin m => gaps i.val) =
      (volume : Measure (Fin m → ℝ)).withDensity (jointDensity m rate) := by
  letI := isProbabilityMeasure_expMeasure hr
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => expMeasure rate)
    Fin.val_injective, Measure.infinitePi_eq_pi, independent_prefix_density m rate hr]

theorem jointDensity_nonnegative (m : ℕ) (rate : ℝ) (hr : 0 < rate)
    (gaps : Fin m → ℝ) (hg : ∀ i, 0 ≤ gaps i) :
    jointDensity m rate gaps = ENNReal.ofReal
      (rate ^ m * Real.exp (-rate * ∑ i, gaps i)) := by
  unfold jointDensity
  simp_rw [exponentialPDF_of_nonneg (hg _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    mul_nonneg hr.le (Real.exp_pos _).le), Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  congr 3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The next exponential gap's survival cancels the elapsed-time factor.
This is the constant Janossy density of a completed unit-work busy period. -/
theorem completed_density (m : ℕ) (rate : ℝ) (hr : 0 < rate)
    (gaps : Fin m → ℝ) (hg : ∀ i, 0 ≤ gaps i) (finish : ℝ) :
    jointDensity m rate gaps * ENNReal.ofReal (Real.exp (-rate * (finish - ∑ i, gaps i))) =
      ENNReal.ofReal (rate ^ m * Real.exp (-rate * finish)) := by
  rw [jointDensity_nonnegative m rate hr gaps hg,
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem surviving_prefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (rate : ℝ) (hr : 0 < rate) (threshold : Ω → ℝ) (ht : Measurable threshold)
    (hn : ∀ x, 0 ≤ threshold x) :
    (((μ.prod (expMeasure rate)).restrict (ExponentialRestart.survive threshold)).map Prod.fst) =
      μ.withDensity (ExponentialRestart.weight rate threshold) := by
  letI := isProbabilityMeasure_expMeasure hr
  have he := congrArg (fun ν : Measure (Ω × ℝ) => ν.map Prod.fst)
    (ExponentialRestart.residual_joint_law μ hr threshold ht hn)
  rw [Measure.map_map measurable_fst (ExponentialRestart.measurable_residual ht)] at he
  have hc : Prod.fst ∘ ExponentialRestart.residual threshold = (Prod.fst : Ω × ℝ → Ω) := rfl
  rw [hc, Measure.map_fst_prod, measure_univ, one_smul] at he
  exact he

/-- Restrict an actual independent exponential prefix to any measurable
nonnegative gap region, and require the next arrival to occur after finish.
The resulting joint prefix measure has the constant Poisson busy density. -/
theorem completed_prefix_law (m : ℕ) (rate : ℝ) (hr : 0 < rate) (finish : ℝ)
    (s : Set (Fin m → ℝ)) (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ∀ i, 0 ≤ x i) (hFinish : ∀ x ∈ s, ∑ i, x i ≤ finish) :
    (((((Measure.pi (fun _ : Fin m => expMeasure rate)).restrict s).prod (expMeasure rate)).restrict
      (ExponentialRestart.survive (fun x => max 0 (finish - ∑ i, x i)))).map Prod.fst) =
      ((volume : Measure (Fin m → ℝ)).restrict s).withDensity
        (fun _ => ENNReal.ofReal (rate ^ m * Real.exp (-rate * finish))) := by
  letI := isProbabilityMeasure_expMeasure hr
  have ht : Measurable (fun x : Fin m → ℝ => max 0 (finish - ∑ i, x i)) := by fun_prop
  rw [surviving_prefix _ rate hr _ ht (fun x => le_max_left _ _),
    independent_prefix_density m rate hr, restrict_withDensity hs, ← withDensity_mul _ (measurable_jointDensity m rate)
      (ExponentialRestart.measurable_weight rate ht)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have hm : max 0 (finish - ∑ i, x i) = finish - ∑ i, x i :=
    max_eq_right (sub_nonneg.mpr (hFinish x hx))
  simp only [Pi.mul_apply, ExponentialRestart.weight, hm]
  exact completed_density m rate hr x (hg x hx) finish
end ButterflyQueues.PSPoissonPrefix