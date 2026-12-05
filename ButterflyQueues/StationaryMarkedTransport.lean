module

public import ButterflyQueues.LittleLaw
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Factorization of a stationary marked first-moment measure

Translation invariance in the time coordinate and locally finite expected time
counts force a marked measure on real time times durations to be Lebesgue
measure times the expected duration-mark counts in a unit interval. No
independence of the duration marks is required. Haar uniqueness is used only
on the real time axis; the duration-coordinate measure is constructed.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace ButterflyQueues
namespace StationaryMarkedTransport

variable {E : Type*} [MeasurableSpace E]

/-- Translate arrival epochs while retaining duration marks. -/
def translate (shift : ℝ) (event : (ℝ × E)) : (ℝ × E) := (shift + event.1, event.2)

/-- Translation of a marked event is measurable. -/
theorem measurable_translate (shift : ℝ) : Measurable (translate (E := E) shift) := by
  exact (measurable_const.add measurable_fst).prodMk measurable_snd

/-- The time marginal for packets whose duration belongs to a set. -/
noncomputable def timeSlice (M : Measure (ℝ × E)) (marks : Set E) : Measure ℝ :=
  (M.restrict (Set.univ ×ˢ marks)).map Prod.fst

/-- The mark-count measure in the unit time interval. -/
noncomputable def unitMarks (M : Measure (ℝ × E)) : Measure E :=
  (M.restrict (Set.Ioc 0 1 ×ˢ Set.univ)).map Prod.snd

/-- A time slice is exactly the marked measure on the corresponding rectangle. -/
theorem timeSlice_apply (M : Measure (ℝ × E)) (marks : Set E)
    (times : Set ℝ) (hTimes : MeasurableSet times) :
    timeSlice M marks times = M (times ×ˢ marks) := by
  rw [timeSlice, Measure.map_apply measurable_fst hTimes,
    Measure.restrict_apply (measurable_fst hTimes)]
  congr 1
  ext event
  simp

/-- Unit-window mark counts are the marked measure of the unit rectangle. -/
theorem unitMarks_apply (M : Measure (ℝ × E)) (marks : Set E)
    (hMarks : MeasurableSet marks) :
    unitMarks M marks = M (Set.Ioc 0 1 ×ˢ marks) := by
  rw [unitMarks, Measure.map_apply measurable_snd hMarks,
    Measure.restrict_apply (measurable_snd hMarks)]
  congr 1
  ext event
  simp [and_comm]

/-- Local finiteness of total expected arrivals controls every mark slice. -/
theorem timeSlice_finiteOnCompacts (M : Measure (ℝ × E))
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)] (marks : Set E) :
    IsFiniteMeasureOnCompacts (timeSlice M marks) := by
  constructor
  intro compact hCompact
  rw [timeSlice_apply M marks compact hCompact.measurableSet]
  have hBound : M (compact ×ˢ marks) ≤ (M.map Prod.fst) compact := by
    rw [Measure.map_apply measurable_fst hCompact.measurableSet]
    apply measure_mono
    intro event hEvent
    exact hEvent.1
  exact lt_of_le_of_lt hBound hCompact.measure_lt_top

/-- The unit-window mark measure has finite mass. -/
theorem unitMarks_finite (M : Measure (ℝ × E))
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)] : IsFiniteMeasure (unitMarks M) := by
  constructor
  rw [unitMarks_apply M Set.univ MeasurableSet.univ]
  have hBound : M (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ≤
      (M.map Prod.fst) (Set.Icc 0 1) := by
    rw [Measure.map_apply measurable_fst measurableSet_Icc]
    apply measure_mono
    intro event hEvent
    exact ⟨hEvent.1.1.le, hEvent.1.2⟩
  exact lt_of_le_of_lt hBound isCompact_Icc.measure_lt_top

/-- Time-translation invariance passes to each fixed mark slice. -/
theorem timeSlice_invariant (M : Measure (ℝ × E))
    (hStationary : ∀ shift, M.map (translate (E := E) shift) = M)
    (marks : Set E) (hMarks : MeasurableSet marks) :
    (timeSlice M marks).IsAddLeftInvariant := by
  constructor
  intro shift
  ext times hTimes
  have hShift : Measurable (fun time : ℝ => shift + time) :=
    measurable_const.add measurable_id
  rw [Measure.map_apply hShift hTimes,
    timeSlice_apply M marks _ (hTimes.preimage hShift),
    timeSlice_apply M marks times hTimes]
  have h := congrArg (fun measure : Measure (ℝ × E) => measure (times ×ˢ marks))
    (hStationary shift)
  rw [Measure.map_apply (measurable_translate shift) (hTimes.prod hMarks)] at h
  exact h

/-- A stationary marked measure equals Lebesgue measure times its unit-window
mark measure. This is the measure-theoretic core of the Campbell formula. -/
theorem eq_volume_prod_unitMarks (M : Measure (ℝ × E))
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)]
    (hStationary : ∀ shift, M.map (translate (E := E) shift) = M) :
    M = volume.prod (unitMarks M) := by
  let : IsFiniteMeasure (unitMarks M) := unitMarks_finite M
  apply (Measure.prod_eq ?_).symm
  intro times marks hTimes hMarks
  let : IsFiniteMeasureOnCompacts (timeSlice M marks) := timeSlice_finiteOnCompacts M marks
  let : (timeSlice M marks).IsAddLeftInvariant := timeSlice_invariant M hStationary marks hMarks
  let coefficient : ℝ≥0 := addHaarScalarFactor (timeSlice M marks) (volume : Measure ℝ)
  have hHaar : timeSlice M marks = coefficient • (volume : Measure ℝ) :=
    isAddLeftInvariant_eq_smul (timeSlice M marks) (volume : Measure ℝ)
  have hUnit : unitMarks M marks =
      (coefficient : ℝ≥0∞) := by
    rw [unitMarks_apply M marks hMarks, ← timeSlice_apply M marks _ measurableSet_Ioc, hHaar]
    simp
  rw [← timeSlice_apply M marks times hTimes, hHaar]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [← hUnit, mul_comm]

/-- A finite expected count in one unit window suffices for all compact
time windows, once time stationarity has been proved. -/
theorem finite_time_of_unit (M : Measure (ℝ × E))
    (hStationary : ∀ shift, M.map (translate (E := E) shift) = M)
    (hUnit : unitMarks M Set.univ ≠ ∞) : IsFiniteMeasureOnCompacts (M.map Prod.fst) := by
  have hSlice : timeSlice M Set.univ = M.map Prod.fst := by simp [timeSlice]
  let : (timeSlice M Set.univ).IsAddLeftInvariant := timeSlice_invariant M hStationary Set.univ MeasurableSet.univ
  constructor
  intro K hK
  rw [← hSlice]
  apply measure_lt_top_of_isCompact_of_isAddLeftInvariant' (U := Set.Ioc (0 : ℝ) 1) ?_ ?_ hK
  · rw [interior_Ioc]
    exact Set.nonempty_Ioo.mpr zero_lt_one
  · rw [timeSlice_apply M Set.univ _ measurableSet_Ioc]
    rwa [unitMarks_apply M Set.univ MeasurableSet.univ] at hUnit

/-- Move a packet's time origin by an arbitrary finite amount retained
in its mark. The offset may depend on its whole queueing history. -/
def rebase (offset : E → ℝ) (event : ℝ × E) : ℝ × E :=
  (event.1 + offset event.2, event.2)

theorem measurable_rebase (offset : E → ℝ) (hOffset : Measurable offset) :
    Measurable (rebase offset) :=
  (measurable_fst.add (hOffset.comp measurable_snd)).prodMk measurable_snd

theorem rebase_preserving (ν : Measure E) [SFinite ν]
    (offset : E → ℝ) (hOffset : Measurable offset) :
    MeasurePreserving (rebase offset) ((volume : Measure ℝ).prod ν) (volume.prod ν) := by
  have hSkew : MeasurePreserving (fun pair : E × ℝ => (pair.1, pair.2 + offset pair.1))
      (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product
      (measurable_snd.add (hOffset.comp measurable_fst))
      (Filter.Eventually.of_forall (fun m => (measurePreserving_add_right volume (offset m)).map_eq))
  change MeasurePreserving (fun x : ℝ × E => (x.1 + offset x.2, x.2)) (volume.prod ν) (volume.prod ν)
  simpa only [Function.comp_def, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap] using
    (measurePreserving_swap.comp (hSkew.comp measurePreserving_swap))

/-- Stationary marked intensity is unchanged by a mark-dependent finite
time displacement. No independent marking or Poisson hypothesis is used. -/
theorem map_rebase (M : Measure (ℝ × E))
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)]
    (hStationary : ∀ shift, M.map (translate (E := E) shift) = M)
    (offset : E → ℝ) (hOffset : Measurable offset) :
    M.map (rebase offset) = M := by
  let : IsFiniteMeasure (unitMarks M) := unitMarks_finite M
  rw [eq_volume_prod_unitMarks M hStationary]
  exact (rebase_preserving (unitMarks M) offset hOffset).map_eq

/-- The same nonnegative packet reward has the same unit-window mean
whether the window is attached to its original epoch or a displaced epoch. -/
theorem unit_reward_rebase (M : Measure (ℝ × E))
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)]
    (hStationary : ∀ shift, M.map (translate (E := E) shift) = M)
    (offset : E → ℝ) (hOffset : Measurable offset)
    (reward : E → ENNReal) (hReward : Measurable reward) :
    (∫⁻ event, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => reward event.2)
      (event.1 + offset event.2) ∂M) =
    ∫⁻ event, (Set.Ioc (0 : ℝ) 1).indicator (fun _ => reward event.2) event.1 ∂M := by
  classical
  let f : (ℝ × E) → ENNReal :=
    (Prod.fst ⁻¹' Set.Ioc (0 : ℝ) 1).indicator (reward ∘ Prod.snd)
  have hf : Measurable f := (hReward.comp measurable_snd).indicator
    (measurableSet_Ioc.preimage measurable_fst)
  have hMap := map_rebase M hStationary offset hOffset
  have hIntegral := lintegral_map (μ := M) hf (measurable_rebase offset hOffset)
  rw [hMap] at hIntegral
  have hEval (event : ℝ × E) : f event =
      if event.1 ∈ Set.Ioc (0 : ℝ) 1 then reward event.2 else 0 := by simp only [f]; rw [Set.indicator_apply]; simp only [Set.mem_preimage, Function.comp_apply]
  simp_rw [hEval] at hIntegral
  simp only [Set.indicator_apply]
  change (∫⁻ event, if event.1 + offset event.2 ∈ Set.Ioc (0 : ℝ) 1 then reward event.2 else 0 ∂M) =
    ∫⁻ event, if event.1 ∈ Set.Ioc (0 : ℝ) 1 then reward event.2 else 0 ∂M
  exact hIntegral.symm

end StationaryMarkedTransport
end ButterflyQueues
