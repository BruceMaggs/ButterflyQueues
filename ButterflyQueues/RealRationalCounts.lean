module
public import ButterflyQueues.LCFSStateInterior
public import Mathlib.Topology.Instances.Rat

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

namespace ButterflyQueues.RealRationalCounts

def intervals : Set (Set ℝ) := range (fun ab : ℚ × ℚ => Ioc (ab.1 : ℝ) (ab.2 : ℝ))

theorem generates : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom intervals := by
  change borel ℝ = _
  apply le_antisymm
  · have hDense : Dense (range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
    rw [hDense.borel_eq_generateFrom_Ioc_mem]
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact measurableSet_Ioc

theorem piSystem : IsPiSystem intervals := by
  rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨c, d⟩, rfl⟩ _
  refine ⟨(max a c, min b d), ?_⟩
  simp only [Ioc_inter_Ioc, Rat.cast_max, Rat.cast_min]

def encode (μ : Measure ℝ) (ab : ℚ × ℚ) : ℝ≥0∞ := μ (Ioc (ab.1 : ℝ) (ab.2 : ℝ))

theorem measurable_encode : Measurable encode :=
  measurable_pi_iff.mpr (fun _ => Measure.measurable_coe measurableSet_Ioc)

/-- A finite measure is determined by its counts on rational half-open
intervals. The target measure need not be assumed finite in advance. -/
theorem eq_of_encode_eq (μ ν : Measure ℝ) [IsFiniteMeasure μ] (h : encode μ = encode ν) : μ = ν := by
  apply Measure.ext_of_generateFrom_of_cover_subset generates piSystem
    (T := range RealIntervalRing.window) ?_ (countable_range _) ?_ ?_ ?_
  · rintro _ ⟨n, rfl⟩
    refine ⟨(-(n : ℚ), n), ?_⟩
    simp [RealIntervalRing.window]
  · rw [sUnion_range, RealIntervalRing.windows_cover]
  · intro s _
    exact measure_ne_top _ _
  · rintro _ ⟨ab, rfl⟩
    exact congrFun h ab

theorem counting_univ (list : List ℝ) : FiniteCounting.counting list univ = (list.length : ℝ≥0∞) := by
  induction list with
  | nil => simp [LCFSChildRelabel.counting_nil]
  | cons x rest ih =>
    rw [LCFSChildRelabel.counting_cons, add_apply, ih]
    simp [add_comm]

theorem counting_finite (list : List ℝ) : IsFiniteMeasure (FiniteCounting.counting list) :=
  ⟨by rw [counting_univ]; exact ENNReal.natCast_lt_top _⟩

/-- Sorted finite point lists can be identified by countably many Borel
observations; this is the injectivity needed for a measurable decoder. -/
theorem sorted_eq_of_encode_eq {left right : List ℝ} (hLeft : left.SortedLE) (hRight : right.SortedLE)
    (h : encode (FiniteCounting.counting left) = encode (FiniteCounting.counting right)) : left = right := by
  have := counting_finite left
  exact FiniteCountingUniqueness.sorted_eq_of_counting_eq hLeft hRight (eq_of_encode_eq _ _ h)

end ButterflyQueues.RealRationalCounts
