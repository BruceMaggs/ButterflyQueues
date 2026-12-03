module

public import ButterflyQueues.LittleLaw
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity

-- This project does not use mathlib's required copyright/license header.
set_option linter.style.header false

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
namespace MarkedCampbell

abbrev Mark := LittleLaw.PacketMark

/-- Translate arrival epochs while retaining duration marks. -/
def translate (shift : ℝ) (event : Mark) : Mark := (shift + event.1, event.2)

/-- Translation of a marked event is measurable. -/
theorem measurable_translate (shift : ℝ) : Measurable (translate shift) := by
  exact (measurable_const.add measurable_fst).prodMk measurable_snd

/-- The time marginal for packets whose duration belongs to a set. -/
noncomputable def timeSlice (M : Measure Mark) (marks : Set ℝ≥0) : Measure ℝ :=
  (M.restrict (Set.univ ×ˢ marks)).map Prod.fst

/-- The mark-count measure in the unit time interval. -/
noncomputable def unitMarks (M : Measure Mark) : Measure ℝ≥0 :=
  (M.restrict (Set.Ioc 0 1 ×ˢ Set.univ)).map Prod.snd

/-- A time slice is exactly the marked measure on the corresponding rectangle. -/
theorem timeSlice_apply (M : Measure Mark) (marks : Set ℝ≥0)
    (times : Set ℝ) (hTimes : MeasurableSet times) :
    timeSlice M marks times = M (times ×ˢ marks) := by
  rw [timeSlice, Measure.map_apply measurable_fst hTimes,
    Measure.restrict_apply (measurable_fst hTimes)]
  congr 1
  ext event
  simp

/-- Unit-window mark counts are the marked measure of the unit rectangle. -/
theorem unitMarks_apply (M : Measure Mark) (marks : Set ℝ≥0)
    (hMarks : MeasurableSet marks) :
    unitMarks M marks = M (Set.Ioc 0 1 ×ˢ marks) := by
  rw [unitMarks, Measure.map_apply measurable_snd hMarks,
    Measure.restrict_apply (measurable_snd hMarks)]
  congr 1
  ext event
  simp [and_comm]

/-- Local finiteness of total expected arrivals controls every mark slice. -/
theorem timeSlice_finiteOnCompacts (M : Measure Mark)
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)] (marks : Set ℝ≥0) :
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
theorem unitMarks_finite (M : Measure Mark)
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
theorem timeSlice_invariant (M : Measure Mark)
    (hStationary : ∀ shift, M.map (translate shift) = M)
    (marks : Set ℝ≥0) (hMarks : MeasurableSet marks) :
    (timeSlice M marks).IsAddLeftInvariant := by
  constructor
  intro shift
  ext times hTimes
  have hShift : Measurable (fun time : ℝ => shift + time) :=
    measurable_const.add measurable_id
  rw [Measure.map_apply hShift hTimes,
    timeSlice_apply M marks _ (hTimes.preimage hShift),
    timeSlice_apply M marks times hTimes]
  have h := congrArg (fun measure : Measure Mark => measure (times ×ˢ marks))
    (hStationary shift)
  rw [Measure.map_apply (measurable_translate shift) (hTimes.prod hMarks)] at h
  exact h

/-- A stationary marked measure equals Lebesgue measure times its unit-window
mark measure. This is the measure-theoretic core of the Campbell formula. -/
theorem eq_volume_prod_unitMarks (M : Measure Mark)
    [IsFiniteMeasureOnCompacts (M.map Prod.fst)]
    (hStationary : ∀ shift, M.map (translate shift) = M) :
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

end MarkedCampbell
end ButterflyQueues
