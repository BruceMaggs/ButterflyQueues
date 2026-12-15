module
public import ButterflyQueues.BilateralStreamAlignment
public import ButterflyQueues.SlottedBypassRounding
public import ButterflyQueues.StationaryRouting
public import Mathlib.MeasureTheory.Function.Floor
set_option linter.style.header false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.SlottedBilateralAlignment
open TwoSidedMerge SlottedTime SlottedBypassRounding

theorem measurable_upper (c : Clock) : Measurable (upper c) := by
  have hd : Measurable c.down := by
    unfold Clock.down
    exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.const_mul (c.slots : ℝ)))).div_const _)
  exact (hd.comp measurable_id.neg).neg

theorem upper_grid_translate (c : Clock) (k : ℤ) (t : ℝ) :
    upper c (t + (k : ℝ) / c.slots) = upper c t + (k : ℝ) / c.slots := by
  have hn : (c.slots : ℝ) ≠ 0 := ne_of_gt c.slots_pos
  unfold upper Clock.down
  have hm : (c.slots : ℝ) * -(t + (k : ℝ) / c.slots) = (c.slots : ℝ) * -t - (k : ℝ) := by
    field_simp; ring
  rw [hm, Int.floor_sub_intCast]
  simp only [Int.cast_sub]
  ring

def upperStream (c : Clock) (s : Stream) : Stream where
  time := upper c ∘ s.time
  ordered := (upper_mono c).comp s.ordered
  locallyFinite lo hi := (s.locallyFinite (lo - c.width) hi).subset (by
    intro i h
    have h₁ := upper_lt c (s.time i)
    have h₂ := le_upper c (s.time i)
    exact ⟨by dsimp at h; linarith [h.1], h₂.trans h.2⟩)
  past t := by
    obtain ⟨i, hi⟩ := s.past (t - c.width)
    exact ⟨i, (upper_lt c _).trans_le (by linarith)⟩
  future t := by
    obtain ⟨i, hi⟩ := s.future t
    exact ⟨i, hi.trans_le (le_upper c _)⟩

theorem upperStream_points (c : Clock) (s : Stream) :
    countingMeasure (upperStream c s) = (countingMeasure s).map (upper c) := by
  change (Measure.sum fun i : ℤ => Measure.dirac (upper c (s.time i))) = _
  rw [countingMeasure, Measure.map_sum (measurable_upper c).aemeasurable]
  simp only [Measure.map_dirac' (measurable_upper c)]

def offset (c : Clock) (reference candidate : Stream) : ℤ :=
  BilateralStreamAlignment.offset (upperStream c reference) (upperStream c candidate)

/-- Choose the candidate's origin by its grid counts, retaining its actual
asynchronous times and chronological order within each slot. -/
def align (c : Clock) (reference candidate : Stream) : Stream where
  time i := candidate.time (i + offset c reference candidate)
  ordered := candidate.ordered.comp (fun _ _ h => add_le_add h le_rfl)
  locallyFinite lo hi := Set.Finite.preimage (add_left_injective (offset c reference candidate)).injOn
    (candidate.locallyFinite lo hi)
  past t := by
    obtain ⟨i, hi⟩ := candidate.past t
    exact ⟨i - offset c reference candidate, by simpa using hi⟩
  future t := by
    obtain ⟨i, hi⟩ := candidate.future t
    exact ⟨i - offset c reference candidate, by simpa using hi⟩

theorem align_upper (c : Clock) (reference candidate : Stream)
    (h : (countingMeasure reference).map (upper c) = (countingMeasure candidate).map (upper c))
    (i : ℤ) : upper c ((align c reference candidate).time i) = upper c (reference.time i) := by
  exact (BilateralStreamAlignment.time_eq_shift (upperStream c reference) (upperStream c candidate)
    (by simpa only [upperStream_points] using h) i).symm

theorem align_points (c : Clock) (reference candidate : Stream) :
    countingMeasure (align c reference candidate) = countingMeasure candidate := by
  exact Measure.sum_comp_equiv (Equiv.addRight (offset c reference candidate))
    (fun i => Measure.dirac (candidate.time i))

theorem align_covariance (c : Clock) (k : ℤ) (reference candidate newReference newCandidate : Stream)
    (hPoints : (countingMeasure reference).map (upper c) = (countingMeasure candidate).map (upper c))
    (refOffset candOffset : ℤ)
    (hRef : ∀ i, newReference.time i = reference.time (i + refOffset) + (k : ℝ) / c.slots)
    (hCand : ∀ i, newCandidate.time i = candidate.time (i + candOffset) + (k : ℝ) / c.slots)
    (i : ℤ) :
    (align c newReference newCandidate).time i =
      (align c reference candidate).time (i + refOffset) + (k : ℝ) / c.slots := by
  have hR := BilateralStreamAlignment.cut_translate (upperStream c reference) (upperStream c newReference)
    refOffset ((k : ℝ) / c.slots) 0 (fun j => by
      change upper c (newReference.time j) = _
      rw [hRef, upper_grid_translate]; rfl)
  have hC := BilateralStreamAlignment.cut_translate (upperStream c candidate) (upperStream c newCandidate)
    candOffset ((k : ℝ) / c.slots) 0 (fun j => by
      change upper c (newCandidate.time j) = _
      rw [hCand, upper_grid_translate]; rfl)
  have hD := BilateralStreamAlignment.cut_difference (upperStream c reference) (upperStream c candidate)
    (by simpa only [upperStream_points] using hPoints) (0 - (k : ℝ) / c.slots)
  have ho : offset c newReference newCandidate = offset c reference candidate + refOffset - candOffset := by
    dsimp [offset, BilateralStreamAlignment.offset]
    omega
  change newCandidate.time (i + offset c newReference newCandidate) = _
  rw [hCand, ho]
  congr 1
  change candidate.time (i + (offset c reference candidate + refOffset - candOffset) + candOffset) =
    candidate.time (i + refOffset + offset c reference candidate)
  congr 1
  omega

theorem merge_points (c : Clock) (left right newLeft newRight : Stream)
    (hLeft : (countingMeasure left).map (upper c) = (countingMeasure newLeft).map (upper c))
    (hRight : (countingMeasure right).map (upper c) = (countingMeasure newRight).map (upper c)) :
    (countingMeasure (pointedMerge left right)).map (upper c) =
      (countingMeasure (pointedMerge newLeft newRight)).map (upper c) := by
  simp only [countingMeasure_pointedMerge]
  rw [Measure.map_add, Measure.map_add, hLeft, hRight] <;> exact measurable_upper c

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_offset (c : Clock) (reference candidate : Ω → Stream)
    (hRef : ∀ i, Measurable (fun sample => (reference sample).time i))
    (hCand : ∀ i, Measurable (fun sample => (candidate sample).time i)) :
    Measurable (fun sample => offset c (reference sample) (candidate sample)) := by
  exact (BilateralStreamAlignment.measurable_cut _
    (fun i => (measurable_upper c).comp (hCand i)) 0).sub
    (BilateralStreamAlignment.measurable_cut _
      (fun i => (measurable_upper c).comp (hRef i)) 0)

theorem measurable_align_time (c : Clock) (reference candidate : Ω → Stream)
    (hRef : ∀ i, Measurable (fun sample => (reference sample).time i))
    (hCand : ∀ i, Measurable (fun sample => (candidate sample).time i)) (i : ℤ) :
    Measurable (fun sample => (align c (reference sample) (candidate sample)).time i) := by
  have hEval : Measurable (fun pair : ℤ × Ω => (candidate pair.2).time pair.1) :=
    measurable_from_prod_countable_right hCand
  exact hEval.comp ((measurable_const.add (measurable_offset c reference candidate hRef hCand)).prodMk measurable_id)

/-- Relabeling routing choices to the actual merge's origin preserves the
entire joint upstream/fresh-routing law. The offset depends only on upstream
streams, never on the fresh choices being shifted. -/
theorem routing_joint_law {ι : Type*} (μ : Measure Ω) [SFinite μ]
    (p : unitInterval) (c : Clock) (reference candidate : ι → Ω → Stream)
    (hRef : ∀ v i, Measurable (fun sample => (reference v sample).time i))
    (hCand : ∀ v i, Measurable (fun sample => (candidate v sample).time i)) :
    MeasurePreserving
      (fun pair : Ω × (ι → ℤ → Bool) =>
        (pair.1, StationaryRouting.shiftFamily pair.2
          (fun v => -offset c (reference v pair.1) (candidate v pair.1))))
      (μ.prod (QueueInput.routingInputLaw ι p)) (μ.prod (QueueInput.routingInputLaw ι p)) := by
  exact StationaryRouting.skew_preserving p id (MeasurePreserving.id μ)
    (fun sample v => -offset c (reference v sample) (candidate v sample))
    (fun v => (measurable_offset c (reference v) (candidate v) (hRef v) (hCand v)).neg)

end ButterflyQueues.SlottedBilateralAlignment
