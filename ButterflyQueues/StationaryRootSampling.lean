module
public import ButterflyQueues.LCFSSourceRegeneration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section

namespace ButterflyQueues.StationaryRootSampling

def average (length : ℝ) (f : ℝ → ℝ) : ℝ := (∫ t in 0..length, f t) / length

theorem intervalIntegrable_bounded {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ t, ‖f t‖ ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b := by
  exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b).mono_fun'
    hf.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hBound)

theorem norm_average_le {f : ℝ → ℝ} (hBound : ∀ t, ‖f t‖ ≤ 1)
    {length : ℝ} (hLength : 0 < length) : ‖average length f‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := length) (fun t _ => hBound t)
  simp only [sub_zero, one_mul, abs_of_pos hLength] at h
  simpa only [average, norm_div, Real.norm_eq_abs, abs_of_pos hLength, div_self hLength.ne'] using
    (div_le_div_of_nonneg_right h hLength.le)

/-- Shifting the starting time changes a bounded occupation integral only
through its two boundary intervals. No integrability of the shift is used. -/
theorem norm_average_shift_sub_le {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ t, ‖f t‖ ≤ 1) (shift : ℝ) {length : ℝ} (hLength : 0 < length) :
    ‖average length (fun t => f (t + shift)) - average length f‖ ≤
      2 * |shift| / length := by
  have hi := intervalIntegrable_bounded hf hBound
  have hIdentity := intervalIntegral.integral_interval_sub_interval_comm
    (hi 0 length) (hi shift (length + shift)) (hi 0 shift)
  have hStart := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := shift) (fun t _ => hBound t)
  have hEnd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := length) (b := length + shift) (fun t _ => hBound t)
  simp only [sub_zero, one_mul] at hStart
  simp only [add_sub_cancel_left, one_mul] at hEnd
  have hNorm : ‖(∫ t in 0..length, f t) - ∫ t in shift..length + shift, f t‖ ≤ 2 * |shift| := by
    rw [hIdentity]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold average
  rw [intervalIntegral.integral_comp_add_right, zero_add, ← sub_div, norm_div,
    Real.norm_eq_abs length, abs_of_pos hLength]
  rw [norm_sub_rev] at hNorm
  exact div_le_div_of_nonneg_right hNorm hLength.le

theorem average_shift_sub_tendsto_zero {f : ℝ → ℝ} (hf : Measurable f)
    (hBound : ∀ t, ‖f t‖ ≤ 1) (shift : ℝ) :
    Tendsto (fun length : ℝ => average length (fun t => f (t + shift)) - average length f)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun length hLength =>
    norm_average_shift_sub_le hf hBound shift (by linarith)⟩)
  exact tendsto_const_nhds.div_atTop tendsto_id

section RandomShift
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_average {F : Ω × ℝ → ℝ} (hF : Measurable F)
    {length : ℝ} (hLength : 0 ≤ length) :
    Measurable (fun ω => average length (fun t => F (ω, t))) := by
  have h := (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 length))).measurable
  simpa only [average, intervalIntegral.integral_of_le hLength] using h.div_const length

/-- A finite random change of time origin does not change expected long
occupation averages. The random shift need not have a finite mean. -/
theorem expected_average_random_shift_sub_tendsto_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω × ℝ → ℝ) (hF : Measurable F) (hBound : ∀ ω t, ‖F (ω, t)‖ ≤ 1)
    (shift : Ω → ℝ) (hShift : Measurable shift) :
    Tendsto (fun n : ℕ => ∫ ω,
      average ((n : ℝ) + 1) (fun t => F (ω, t + shift ω)) -
      average ((n : ℝ) + 1) (fun t => F (ω, t)) ∂μ) atTop (𝓝 0) := by
  have hShiftF : Measurable (fun pair : Ω × ℝ => F (pair.1, pair.2 + shift pair.1)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add (hShift.comp measurable_fst)))
  have hLength (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hLengthLimit : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : Ω => (2 : ℝ))
    (f := fun _ => (0 : ℝ))
    (fun n => ((measurable_average hShiftF (hLength n).le).sub
      (measurable_average hF (hLength n).le)).aestronglyMeasurable)
    (integrable_const 2) (fun n => Filter.Eventually.of_forall (fun ω =>
      (norm_sub_le _ _).trans (by
        have ha := norm_average_le (fun t => hBound ω (t + shift ω)) (hLength n)
        have hb := norm_average_le (hBound ω) (hLength n)
        linarith)))
    (Filter.Eventually.of_forall (fun ω =>
      (average_shift_sub_tendsto_zero
        (hF.comp (measurable_const.prodMk measurable_id)) (hBound ω) (shift ω)).comp hLengthLimit))
  simpa only [integral_zero, Pi.sub_apply] using h

theorem expected_average_eq (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω × ℝ → ℝ} (hF : Measurable F) (hBound : ∀ ω t, ‖F (ω, t)‖ ≤ 1)
    (mean : ℝ) (hMean : ∀ t, ∫ ω, F (ω, t) ∂μ = mean)
    {length : ℝ} (hLength : 0 < length) :
    (∫ ω, average length (fun t => F (ω, t)) ∂μ) = mean := by
  have hInt : Integrable F (μ.prod (volume.restrict (Set.Ioc 0 length))) :=
    (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun pair => hBound pair.1 pair.2))
  unfold average
  simp_rw [intervalIntegral.integral_of_le hLength.le]
  rw [integral_div, integral_integral_swap (f := fun ω t => F (ω, t)) hInt]
  simp_rw [hMean]
  rw [← intervalIntegral.integral_of_le hLength.le, intervalIntegral.integral_const]
  simp [hLength.ne']

/-- A common future law after a finite random root determines the stationary
mean of every bounded measurable observation. This is a sampling result,
without an ergodicity or a renewal-convergence assumption. -/
theorem rooted_average_tendsto (μ : Measure Ω) [IsFiniteMeasure μ]
    {R : Type*} [MeasurableSpace R] (ρ : Measure R)
    (F : Ω × ℝ → ℝ) (hF : Measurable F) (hBound : ∀ ω t, ‖F (ω, t)‖ ≤ 1)
    (mean : ℝ) (hMean : ∀ t, ∫ ω, F (ω, t) ∂μ = mean)
    (shift : Ω → ℝ) (hShift : Measurable shift)
    (root : Ω → R) (hRoot : MeasurePreserving root μ ρ)
    (G : R × ℝ → ℝ) (hG : Measurable G)
    (hMatch : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ t → F (ω, t + shift ω) = G (root ω, t)) :
    Tendsto (fun n : ℕ => ∫ r, average ((n : ℝ) + 1) (fun t => G (r, t)) ∂ρ)
      atTop (𝓝 mean) := by
  have hDifference := expected_average_random_shift_sub_tendsto_zero μ F hF hBound shift hShift
  have hShiftF : Measurable (fun pair : Ω × ℝ => F (pair.1, pair.2 + shift pair.1)) :=
    hF.comp (measurable_fst.prodMk (measurable_snd.add (hShift.comp measurable_fst)))
  have hLength (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hValue (n : ℕ) :
      (∫ ω, average ((n : ℝ) + 1) (fun t => F (ω, t + shift ω)) -
        average ((n : ℝ) + 1) (fun t => F (ω, t)) ∂μ) =
      (∫ r, average ((n : ℝ) + 1) (fun t => G (r, t)) ∂ρ) - mean := by
    have hBaseInt : Integrable (fun ω => average ((n : ℝ) + 1) (fun t => F (ω, t))) μ :=
      (integrable_const (1 : ℝ)).mono'
        (measurable_average hF (hLength n).le).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun ω => norm_average_le (hBound ω) (hLength n)))
    have hShiftInt : Integrable (fun ω => average ((n : ℝ) + 1) (fun t => F (ω, t + shift ω))) μ :=
      (integrable_const (1 : ℝ)).mono'
        (measurable_average hShiftF (hLength n).le).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun ω =>
          norm_average_le (fun t => hBound ω (t + shift ω)) (hLength n)))
    rw [integral_sub hShiftInt hBaseInt, expected_average_eq μ hF hBound mean hMean (hLength n)]
    congr 1
    rw [← hRoot.map_eq, integral_map hRoot.measurable.aemeasurable
      (measurable_average hG (hLength n).le).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hMatch] with ω hω
    change (∫ t in 0..(n : ℝ) + 1, F (ω, t + shift ω)) / ((n : ℝ) + 1) =
      (∫ t in 0..(n : ℝ) + 1, G (root ω, t)) / ((n : ℝ) + 1)
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    exact hω t (by simpa only [min_eq_left (hLength n).le] using ht.1)
  simp_rw [hValue] at hDifference
  have h := hDifference.add_const mean
  simpa only [zero_add, sub_add_cancel] using h
end RandomShift
end ButterflyQueues.StationaryRootSampling