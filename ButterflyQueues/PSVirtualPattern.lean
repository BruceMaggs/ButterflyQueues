module
public import ButterflyQueues.PSVirtualCounts
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualPattern

/-- n intermediate virtual births, followed by the final birth epoch. -/
abbrev Frame (n : ℕ) := ℝ × (Fin n → ℝ)

def clock (n : ℕ) (data : Frame n) (i : ℕ) : ℝ :=
  if h0 : i = 0 then 0 else if h : i ≤ n then data.2 ⟨i - 1, by omega⟩ else data.1

@[simp] theorem clock_zero (n : ℕ) (data : Frame n) : clock n data 0 = 0 := by simp [clock]

theorem clock_tail (n : ℕ) (data : Frame n) (i : ℕ) (hi : n + 1 ≤ i) : clock n data i = data.1 := by
  simp only [clock, dite_eq_right (show i ≠ 0 by omega), dite_eq_right (show ¬i ≤ n by omega)]

theorem clock_middle (n : ℕ) (data : Frame n) (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    clock n data i = data.2 ⟨i - 1, by omega⟩ := by simp only [clock, dite_eq_right hi.ne', dite_eq_left hin]

def reverse (n : ℕ) (data : Frame n) : Frame n := (data.1, fun i => data.1 - data.2 i.rev)

theorem reverse_involutive (n : ℕ) : Function.Involutive (reverse n) := by
  intro data
  apply Prod.ext
  · rfl
  · funext i
    simp only [reverse, Fin.rev_rev, sub_sub_cancel]

theorem measurable_reverse (n : ℕ) : Measurable (reverse n) := by
  exact measurable_fst.prodMk (measurable_pi_iff.mpr (fun i =>
    measurable_fst.sub ((measurable_pi_apply i.rev).comp measurable_snd)))

theorem reflected_clock (n : ℕ) (data : Frame n) (i : ℕ) :
    clock n (reverse n data) i = PSVirtualCounts.reflected (n + 2) (clock n data) i := by
  have hLast : n + 2 - 1 = n + 1 := by omega
  unfold PSVirtualCounts.reflected
  rw [hLast, clock_tail n data (n + 1) le_rfl]
  by_cases h0 : i = 0
  · subst i
    rw [clock_zero, Nat.sub_zero, clock_tail n data (n + 1) le_rfl, sub_self]
  · by_cases hTail : n + 1 ≤ i
    · rw [clock_tail n (reverse n data) i hTail, Nat.sub_eq_zero_of_le hTail, clock_zero, sub_zero]
      rfl
    · have hi : 0 < i := by omega
      have hin : i ≤ n := by omega
      rw [clock_middle n (reverse n data) i hi hin,
        clock_middle n data (n + 1 - i) (by omega) (by omega)]
      change data.1 - data.2 (⟨i - 1, by omega⟩ : Fin n).rev = data.1 - data.2 ⟨n + 1 - i - 1, by omega⟩
      congr 1
      apply congrArg data.2
      apply Fin.ext
      simp only [Fin.val_rev]
      omega

def admissible (n : ℕ) : Set (Frame n) :=
  {data | ∀ i : Fin (n + 1), clock n data i.val < clock n data (i.val + 1) ∧
    clock n data (i.val + 1) - clock n data i.val < 1}

theorem clock_monotone (n : ℕ) {data : Frame n} (h : data ∈ admissible n) : Monotone (clock n data) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < n + 1
  · exact (h ⟨i, hi⟩).1.le
  · rw [clock_tail n data i (by omega), clock_tail n data (i + 1) (by omega)]

theorem reverse_admissible (n : ℕ) {data : Frame n} (h : data ∈ admissible n) : reverse n data ∈ admissible n := by
  intro i
  have hi := i.isLt
  have hj := h ⟨n - i.val, by omega⟩
  simp_rw [reflected_clock]
  simp only [PSVirtualCounts.reflected]
  have hA : n + 2 - 1 - i.val = n - i.val + 1 := by omega
  have hB : n + 2 - 1 - (i.val + 1) = n - i.val := by omega
  rw [hA, hB]
  constructor <;> linarith [hj.1, hj.2]

theorem reverse_preimage_admissible (n : ℕ) : reverse n ⁻¹' admissible n = admissible n := by
  ext data
  constructor
  · intro h
    have hh := reverse_admissible n h
    rwa [reverse_involutive] at hh
  · exact reverse_admissible n

theorem measurable_clock (n i : ℕ) : Measurable (fun data : Frame n => clock n data i) := by
  by_cases h0 : i = 0
  · subst i; exact measurable_const
  · by_cases hi : i ≤ n
    · simp only [clock, dite_eq_right h0, dite_eq_left hi]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [clock, dite_eq_right h0, dite_eq_right hi]
      exact measurable_fst

theorem measurableSet_admissible (n : ℕ) : MeasurableSet (admissible n) := by
  simp only [admissible, Set.ofPred_forall, Set.ofPred_and]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_lt (measurable_clock n i.val) (measurable_clock n (i.val + 1))).inter
    (measurableSet_lt ((measurable_clock n (i.val + 1)).sub (measurable_clock n i.val)) measurable_const)

/-- Reflection of a finite virtual birth pattern preserves Lebesgue
measure before any PS input-law identification is used. -/
theorem reverse_preserving (n : ℕ) :
    MeasurePreserving (reverse n) ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  have hPerm : MeasurePreserving (fun r : Fin n → ℝ => fun (i : Fin n) => r i.rev) volume volume := by
    have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm
    convert hp using 1
    funext r i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) Fin.revPerm r i.rev
    simp only [Fin.revPerm_apply, Fin.rev_rev] at hh
    exact hh.symm
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun (L : ℝ) (r : Fin n → ℝ) => fun (i : Fin n) => L - r i.rev)
    (measurable_reverse n).snd
    (Eventually.of_forall (fun L =>
      (((volume : Measure (Fin n → ℝ)).measurePreserving_sub_left (fun _ => L)).comp hPerm).map_eq))

/-- The nonconstant population factor in the virtual-time PS Janossy
density is exactly invariant under reflection. -/
theorem population_product_reflected (n : ℕ) {data : Frame n} (h : data ∈ admissible n) :
    (∏ i ∈ Finset.range (n + 2), max 1 (PSVirtualCounts.backward (clock n data) i)) =
      ∏ i ∈ Finset.range (n + 2), max 1 (PSVirtualCounts.backward (clock n (reverse n data)) i) := by
  have hh := PSVirtualCounts.product_reflected (n + 2) (clock n data) (clock_monotone n h)
  have hClock : clock n (reverse n data) = PSVirtualCounts.reflected (n + 2) (clock n data) :=
    funext (reflected_clock n data)
  rw [hClock]
  exact hh

def populationWeight (n : ℕ) (data : Frame n) : ℕ :=
  ∏ i ∈ Finset.range (n + 2), max 1 (PSVirtualCounts.backward (clock n data) i)

theorem measurable_backward (n i : ℕ) : Measurable (fun data : Frame n => PSVirtualCounts.backward (clock n data) i) := by
  classical
  have hEq : (fun data : Frame n => PSVirtualCounts.backward (clock n data) i) =
      (fun data => ∑ j ∈ Finset.range i, if clock n data i - clock n data j < 1 then (1 : ℕ) else 0) := by
    funext data
    rw [PSVirtualCounts.backward, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hEq]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_lt ((measurable_clock n i).sub (measurable_clock n j)) measurable_const)
    measurable_const measurable_const

theorem measurable_populationWeight (n : ℕ) : Measurable (populationWeight n) := by
  apply Finset.measurable_prod
  intro i _
  exact (measurable_of_countable (fun k : ℕ => max 1 k)).comp (measurable_backward n i)

def density (n : ℕ) : Frame n → ENNReal := (admissible n).indicator (fun data => (populationWeight n data : ENNReal))

theorem measurable_density (n : ℕ) : Measurable (density n) :=
  ((measurable_of_countable (fun k : ℕ => (k : ENNReal))).comp (measurable_populationWeight n)).indicator
    (measurableSet_admissible n)

theorem density_reverse (n : ℕ) (data : Frame n) : density n (reverse n data) = density n data := by
  classical
  by_cases hg : data ∈ admissible n
  · have hr := reverse_admissible n hg
    simp only [density, Set.indicator_of_mem hg, Set.indicator_of_mem hr]
    exact congrArg (fun k : ℕ => (k : ENNReal)) (population_product_reflected n hg).symm
  · have hr : reverse n data ∉ admissible n := by
      intro h
      have hh := reverse_admissible n h
      rw [reverse_involutive] at hh
      exact hg hh
    simp only [density, Set.indicator_of_notMem hg, Set.indicator_of_notMem hr]

def weightedLaw (n : ℕ) : Measure (Frame n) :=
  ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity (density n)

/-- Reversal of the complete virtual busy-pattern reference density.
Identification with the source-driven stopped Poisson law is separate. -/
theorem weightedLaw_reverse_preserving (n : ℕ) :
    MeasurePreserving (reverse n) (weightedLaw n) (weightedLaw n) := by
  classical
  refine ⟨measurable_reverse n, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_reverse n) hs, weightedLaw,
    withDensity_apply _ (hs.preimage (measurable_reverse n)), withDensity_apply _ hs]
  calc
    _ = ∫⁻ data, s.indicator (density n) (reverse n data) ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
      rw [← lintegral_indicator (hs.preimage (measurable_reverse n))]
      apply lintegral_congr
      intro data
      change (if reverse n data ∈ s then density n data else 0) =
        (if reverse n data ∈ s then density n (reverse n data) else 0)
      rw [density_reverse]
    _ = _ := by
      rw [(reverse_preserving n).lintegral_comp ((measurable_density n).indicator hs), lintegral_indicator hs]

def referenceLaw (n : ℕ) (rate : NNReal) : Measure (Frame n) :=
  ENNReal.ofReal (Real.exp (-(rate : ℝ) * (n + 2 : ℕ)) * (rate : ℝ) ^ (n + 1)) • weightedLaw n

theorem referenceLaw_reverse_preserving (n : ℕ) (rate : NNReal) :
    MeasurePreserving (reverse n) (referenceLaw n rate) (referenceLaw n rate) := by
  refine ⟨measurable_reverse n, ?_⟩
  rw [referenceLaw, Measure.map_smul _ (measurable_reverse n).aemeasurable,
    (weightedLaw_reverse_preserving n).map_eq]
end ButterflyQueues.PSVirtualPattern