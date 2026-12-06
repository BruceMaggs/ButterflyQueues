module
public import ButterflyQueues.PSVirtualLifetimes
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal
noncomputable section
namespace ButterflyQueues.PSVirtualPatternPaths
open PSVirtualPattern

def births (n : ℕ) (data : Frame n) : Fin (n + 2) → ℝ := fun i => clock n data i

theorem births_reversed (n : ℕ) (data : Frame n) :
    births n (reverse n data) = PSVirtualLifetimes.reverse data.1 (births n data) := by
  funext i
  unfold births
  rw [reflected_clock]
  unfold PSVirtualCounts.reflected PSVirtualLifetimes.reverse
  rw [clock_tail n data (n + 2 - 1) (by omega)]
  congr 1
  congr 1
  simp only [Fin.val_rev]
  omega

def observe (n : ℕ) (data : Frame n) : Fin (n + 2) → ℝ × ℝ := fun i =>
  (PSVirtualLifetimes.arrival (births n data) i, PSVirtualLifetimes.departure (births n data) i)

def reverseRecords (n : ℕ) (records : Fin (n + 2) → ℝ × ℝ) : Fin (n + 2) → ℝ × ℝ :=
  fun i => ((n + 2 : ℝ) - (records i.rev).2, (n + 2 : ℝ) - (records i.rev).1)

theorem observe_reversed (n : ℕ) (data : Frame n) :
    observe n (reverse n data) = reverseRecords n (observe n data) := by
  funext i
  apply Prod.ext
  · change PSVirtualLifetimes.arrival (births n (reverse n data)) i = _
    rw [births_reversed]
    simpa only [Fin.rev_rev, Nat.cast_add, Nat.cast_ofNat, reverseRecords, observe] using
      PSVirtualLifetimes.arrival_reflected data.1 (births n data) i.rev
  · change PSVirtualLifetimes.departure (births n (reverse n data)) i = _
    rw [births_reversed]
    simpa only [Fin.rev_rev, Nat.cast_add, Nat.cast_ofNat, reverseRecords, observe] using
      PSVirtualLifetimes.departure_reflected data.1 (births n data) i.rev

theorem measurable_observe (n : ℕ) : Measurable (observe n) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold observe PSVirtualLifetimes.arrival PSVirtualLifetimes.departure
    PSVirtualLifetimes.clock PSVirtualLifetimes.clip births
  have hc (j : Fin (n + 2)) : Measurable (fun data : Frame n => clock n data j) := by
    unfold clock
    split_ifs <;> fun_prop
  exact (Finset.measurable_sum _ (fun j _ =>
    measurable_const.min (measurable_const.max ((hc i).sub (hc j))))).prodMk
      (Finset.measurable_sum _ (fun j _ =>
        measurable_const.min (measurable_const.max (((hc i).add measurable_const).sub (hc j)))))

theorem measurable_reverseRecords (n : ℕ) : Measurable (reverseRecords n) := by
  unfold reverseRecords
  fun_prop

/-- The finite virtual reference law, observed as physical packet lifetimes,
is invariant under time reflection and arrival/departure interchange.
Identification with the source-driven busy-period law is a separate step. -/
theorem reference_records_reversal (n : ℕ) (rate : NNReal) :
    MeasurePreserving (reverseRecords n)
      ((referenceLaw n rate).map (observe n)) ((referenceLaw n rate).map (observe n)) := by
  refine ⟨measurable_reverseRecords n, ?_⟩
  rw [Measure.map_map (measurable_reverseRecords n) (measurable_observe n)]
  have he : reverseRecords n ∘ observe n = observe n ∘ reverse n :=
    funext (fun data => (observe_reversed n data).symm)
  rw [he, ← Measure.map_map (measurable_observe n) (measurable_reverse n),
    (referenceLaw_reverse_preserving n rate).map_eq]
end ButterflyQueues.PSVirtualPatternPaths