module
public import ButterflyQueues.PoissonCloud
public import ButterflyQueues.LCFSBusyLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ButterflyQueues.LCFSInterruptionInput
open PoissonCloud

/-- The local interruption cloud in the existing LCFS construction has
exactly the Poisson-cloud law; this is a law equality, not an assumption. -/
theorem local_cloud_preserving (rate : ℝ≥0) (job : ℕ) :
    MeasurePreserving (fun sample : LCFSBusyLaw.Sample => (sample.1 (job : ℤ), sample.2 job))
      (LCFSBusyLaw.law rate) (law rate (volume : Measure unitInterval)) := by
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => poissonMeasure rate) (job : ℤ)).prod
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))) job)

theorem local_generating_functional (rate : ℝ≥0) (job : ℕ)
    {f : unitInterval → ℝ} (hf : Measurable f)
    (hNonneg : ∀ x, 0 ≤ f x) (hBound : ∀ x, f x ≤ 1) :
    (∫ sample : LCFSBusyLaw.Sample,
      product f (sample.1 (job : ℤ), sample.2 job) ∂LCFSBusyLaw.law rate) =
      Real.exp ((rate : ℝ) * ((∫ x, f x ∂(volume : Measure unitInterval)) - 1)) := by
  have hMap := (local_cloud_preserving rate job).map_eq
  calc
    _ = ∫ sample, product f sample ∂(LCFSBusyLaw.law rate).map
        (fun sample : LCFSBusyLaw.Sample => (sample.1 (job : ℤ), sample.2 job)) :=
      (integral_map (local_cloud_preserving rate job).measurable.aemeasurable
        (measurable_product hf).aestronglyMeasurable).symm
    _ = _ := by rw [hMap]; exact generating_functional rate _ hf hNonneg hBound

end ButterflyQueues.LCFSInterruptionInput
