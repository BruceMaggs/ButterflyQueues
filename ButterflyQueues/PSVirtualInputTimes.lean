module
public import ButterflyQueues.PSVirtualFrameCoordinates
public import ButterflyQueues.PSVirtualPatternPaths
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSVirtualInputTimes
open PSVirtualLifetimes

/-- The full clipped service clock gives exactly the same arrival epochs
as the causal prefix clock; future jobs contribute zero service. -/
theorem arrival_eq_physical {m : ℕ} (b : Fin (m + 1) → ℝ)
    (hMono : Monotone b) (h0 : b 0 = 0) (i : Fin m) :
    arrival b i.succ = PSVirtualClock.physical (fun j : Fin m => b j.succ) i := by
  classical
  have hnon : 0 ≤ b i.succ := by
    rw [← h0]
    exact hMono (Fin.zero_le _)
  unfold arrival clock PSVirtualClock.physical
  rw [Fin.sum_univ_succ]
  rw [h0, sub_zero]
  have hroot : clip (b i.succ) = min 1 (b i.succ) := by
    rw [clip, max_eq_right hnon]
  rw [hroot]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hji : j < i
  · have hsub : 0 ≤ b i.succ - b j.succ := sub_nonneg.mpr (hMono (Fin.succ_le_succ_iff.mpr hji.le))
    rw [ite_eq_left hji, clip, max_eq_right hsub]
  · have hsub : b i.succ - b j.succ ≤ 0 := sub_nonpos.mpr (hMono (Fin.succ_le_succ_iff.mpr (le_of_not_gt hji)))
    rw [ite_eq_right hji, clip, max_eq_left hsub, min_eq_right zero_le_one]

theorem root_arrival_zero {m : ℕ} (b : Fin (m + 1) → ℝ) (hMono : Monotone b) :
    arrival b 0 = 0 := by
  unfold arrival clock
  apply Finset.sum_eq_zero
  intro i hi
  unfold clip
  rw [max_eq_left (sub_nonpos.mpr (hMono (Fin.zero_le _))), min_eq_right zero_le_one]

theorem busy_end {m : ℕ} (b : Fin (m + 1) → ℝ) (hMono : Monotone b) :
    clock b (b (Fin.last m) + 1) = (m + 1 : ℝ) := by
  unfold clock
  have ht (i : Fin (m + 1)) : clip (b (Fin.last m) + 1 - b i) = 1 := by
    have hb := hMono (Fin.le_last i)
    unfold clip
    rw [max_eq_right (by linarith : 0 ≤ b (Fin.last m) + 1 - b i), min_eq_left (by linarith)]
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- Arrival coordinates in the reversed finite-path construction are the
actual physical coordinates whose source law has already been identified. -/
theorem pattern_arrival (n : ℕ) {data : PSVirtualPattern.Frame n}
    (hg : data ∈ PSVirtualPattern.admissible n) (i : Fin (n + 1)) :
    (PSVirtualPatternPaths.observe n data i.succ).1 =
      PSVirtualClock.physical (PSVirtualFrameCoordinates.vector n data) i := by
  have hm : Monotone (PSVirtualPatternPaths.births n data) := by
    intro i j hij
    exact PSVirtualPattern.clock_monotone n hg hij
  exact arrival_eq_physical (PSVirtualPatternPaths.births n data) hm
    (PSVirtualPattern.clock_zero n data) i

theorem reference_admissible (n : ℕ) (rate : NNReal) :
    ∀ᵐ data ∂PSVirtualPattern.referenceLaw n rate, data ∈ PSVirtualPattern.admissible n := by
  classical
  apply ae_iff.mpr
  change PSVirtualPattern.referenceLaw n rate (PSVirtualPattern.admissible n)ᶜ = 0
  rw [PSVirtualPattern.referenceLaw, Measure.smul_apply]
  have hs := PSVirtualPattern.measurableSet_admissible n
  have hz : PSVirtualPattern.weightedLaw n (PSVirtualPattern.admissible n)ᶜ = 0 := by
    rw [PSVirtualPattern.weightedLaw, PSVirtualPattern.density, withDensity_indicator hs,
      withDensity_apply _ hs.compl, Measure.restrict_restrict hs.compl]
    simp
  rw [hz, smul_zero]

/-- The arrivals observed on the finite PS lifetime pattern have precisely
the actual stopped Poisson arrival law, including its original routing-free
arrival coordinates. -/
theorem observed_source_arrival_law (n : ℕ) (rate : NNReal) (hr : 0 < rate) :
    (PSVirtualPattern.referenceLaw n rate).map
      (fun data => fun i : Fin (n + 1) => (PSVirtualPatternPaths.observe n data i.succ).1) =
      ((Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.expMeasure rate)).restrict
        (PSPoissonBusyInput.busyEvent (n + 1))).map
        (fun gaps => PSArrivalCoordinates.cumulative (n + 1) (fun i => gaps i.val)) := by
  have he : (fun data => fun i : Fin (n + 1) => (PSVirtualPatternPaths.observe n data i.succ).1) =ᵐ[
      PSVirtualPattern.referenceLaw n rate] (PSVirtualClock.physical ∘ PSVirtualFrameCoordinates.vector n) := by
    filter_upwards [reference_admissible n rate] with data hg
    funext i
    exact pattern_arrival n hg i
  exact (Measure.map_congr he).trans
    (PSVirtualFrameCoordinates.reference_source_identification n rate hr).map_eq
end ButterflyQueues.PSVirtualInputTimes