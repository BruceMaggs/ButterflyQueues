module
public import ButterflyQueues.PoissonFirstKernel
public import ButterflyQueues.LCFSFirstInterruption

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonMinimum
open PoissonPattern PoissonFirstKernel
local instance : Inhabited unitInterval := ⟨0⟩

def minIndex : ℕ → (ℕ → unitInterval) → ℕ
  | 0, _ => 0
  | n + 1, marks => if marks n < marks (minIndex n marks) then n else minIndex n marks

theorem minIndex_lt (n : ℕ) (marks : ℕ → unitInterval) (hn : 0 < n) : minIndex n marks < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; simp [minIndex]
    · have hOld := ih (by omega)
      rw [minIndex]
      split_ifs <;> omega

theorem minIndex_le (n : ℕ) (marks : ℕ → unitInterval) (hn : 0 < n) :
    ∀ k < n, marks (minIndex n marks) ≤ marks k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      intro k hk
      have hk0 : k = 0 := by omega
      subst k; simp [minIndex]
    · have hOld := ih (by omega)
      intro k hk
      rw [minIndex]
      split_ifs with hLast
      · by_cases hkn : k = n
        · subst k; exact le_rfl
        · exact hLast.le.trans (hOld k (by omega))
      · by_cases hkn : k = n
        · subst k; exact le_of_not_gt hLast
        · exact hOld k (by omega)

theorem minIndex_strict (n : ℕ) (marks : ℕ → unitInterval) (hn : 0 < n)
    (hi : Function.Injective marks) (k : ℕ) (hk : k < n) (hNe : k ≠ minIndex n marks) :
    marks (minIndex n marks) < marks k := by
  apply lt_of_le_of_ne (minIndex_le n marks hn k hk)
  intro he
  exact hNe (hi he).symm

theorem measurable_minIndex (n : ℕ) : Measurable (minIndex n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hOld : Measurable (fun marks : ℕ → unitInterval => marks (minIndex n marks)) :=
      FiniteListSpace.measurable_eval (fun marks => marks) (fun k => measurable_pi_apply k) (minIndex n) ih
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply n) hOld) measurable_const ih

theorem swap_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : Equiv.swap 0 i j < n := by
  by_cases h0 : j = 0
  · subst j; simpa using hi
  · by_cases hji : j = i
    · subst j; simp; omega
    · simpa only [Equiv.swap_apply_of_ne_of_ne h0 hji] using hj

theorem remaining_above_iff (n i : ℕ) (hi : i < n) (marks : ℕ → unitInterval) (x : unitInterval) :
    encode (n - 1, PoissonCloudMecke.remove i marks) ∈ inside (Set.Ioi x) ↔
      ∀ j < n, j ≠ i → x < marks j := by
  change (fun k : Fin (n - 1) => PoissonCloudMecke.remove i marks k) ∈
    vectorList (n - 1) ⁻¹' inside (Set.Ioi x) ↔ _
  rw [vectorList_preimage_inside]
  simp only [Set.mem_univ_pi, Set.mem_Ioi, PoissonCloudMecke.remove]
  constructor
  · intro h j hj hji
    let a := Equiv.swap 0 i j
    have ha : a < n := swap_lt hi hj
    have ha0 : a ≠ 0 := by
      intro hz
      have he : Equiv.swap 0 i j = Equiv.swap 0 i i := by simpa using hz
      exact hji ((Equiv.swap 0 i).injective he)
    have hPos : 0 < a := by omega
    have hk : a - 1 < n - 1 := by omega
    have hStep := h (⟨a - 1, hk⟩ : Fin (n - 1))
    change x < marks (Equiv.swap 0 i (a - 1 + 1)) at hStep
    rw [show a - 1 + 1 = a by omega] at hStep
    simpa only [a, Equiv.swap_apply_self] using hStep
  · intro h k
    have hj : Equiv.swap 0 i (k.val + 1) < n := swap_lt hi (by have := k.isLt; omega)
    have hji : Equiv.swap 0 i (k.val + 1) ≠ i := by
      intro he
      have he' : Equiv.swap 0 i (k.val + 1) = Equiv.swap 0 i 0 := by simpa using he
      have := (Equiv.swap 0 i).injective he'
      omega
    exact h _ hj hji

def firstDatum (sample : Cloud) : unitInterval × List unitInterval :=
  (sample.2 (minIndex sample.1 sample.2),
    encode (sample.1 - 1, PoissonCloudMecke.remove (minIndex sample.1 sample.2) sample.2))

def firstObservation (F : unitInterval × List unitInterval → ℝ≥0∞) (sample : Cloud) : ℝ≥0∞ :=
  if sample.1 = 0 then 0 else F (firstDatum sample)

theorem selectedSum_eq_firstObservation (F : unitInterval × List unitInterval → ℝ≥0∞)
    (sample : Cloud) (hInjective : Function.Injective sample.2) :
    PoissonCloudMecke.selectedSum (minTest F) sample = firstObservation F sample := by
  rcases sample with ⟨n, marks⟩
  by_cases hn : n = 0
  · subst n; simp [PoissonCloudMecke.selectedSum, firstObservation]
  · have hPos : 0 < n := by omega
    let chosen : Fin n := ⟨minIndex n marks, minIndex_lt n marks hPos⟩
    have hAbove : encode (n - 1, PoissonCloudMecke.remove chosen.val marks) ∈ inside (Set.Ioi (marks chosen)) := by
      apply (remaining_above_iff n chosen.val chosen.isLt marks (marks chosen)).mpr
      intro j hj hNe
      exact minIndex_strict n marks hPos hInjective j hj hNe
    have hZero (i : Fin n) (hNe : i ≠ chosen) : minTest F (marks i, n - 1, PoissonCloudMecke.remove i marks) = 0 := by
      have hNot : encode (n - 1, PoissonCloudMecke.remove i marks) ∉ inside (Set.Ioi (marks i)) := by
        intro hi
        have hVal : chosen.val ≠ i.val := by intro he; exact hNe (Fin.ext he.symm)
        have hWrong := (remaining_above_iff n i.val i.isLt marks (marks i)).mp hi chosen.val chosen.isLt hVal
        exact not_lt_of_ge (minIndex_le n marks hPos i.val i.isLt) hWrong
      change restrictedTest F (marks i, encode (n - 1, PoissonCloudMecke.remove i marks)) = 0
      rw [restrictedTest_apply, Set.indicator_of_notMem hNot]
    unfold PoissonCloudMecke.selectedSum
    rw [Finset.sum_eq_single chosen (by intro i _ hi; exact hZero i hi) (by simp)]
    change restrictedTest F (marks chosen, encode (n - 1, PoissonCloudMecke.remove chosen.val marks)) = _
    rw [restrictedTest_apply, Set.indicator_of_mem hAbove]
    simp only [firstObservation, hn, ↓reduceIte, firstDatum]
    rfl

theorem measurable_firstDatum : Measurable firstDatum := by
  have hIndex : Measurable (fun sample : Cloud => minIndex sample.1 sample.2) :=
    measurable_from_prod_countable_right measurable_minIndex
  have hValue : Measurable (fun sample : Cloud => sample.2 (minIndex sample.1 sample.2)) :=
    FiniteListSpace.measurable_eval (fun sample : Cloud => sample.2)
      (fun k => (measurable_pi_apply k).comp measurable_snd) _ hIndex
  have hTail : Measurable (fun sample : Cloud => PoissonCloudMecke.remove (minIndex sample.1 sample.2) sample.2) := by
    apply measurable_pi_iff.mpr
    intro k
    have hCoordinate : Measurable (fun sample : Cloud => Equiv.swap 0 (minIndex sample.1 sample.2) (k + 1)) :=
      (measurable_of_countable (fun i : ℕ => Equiv.swap 0 i (k + 1))).comp hIndex
    exact FiniteListSpace.measurable_eval (fun sample : Cloud => sample.2)
      (fun j => (measurable_pi_apply j).comp measurable_snd) _ hCoordinate
  have hCount : Measurable (fun sample : Cloud => sample.1 - 1) :=
    (measurable_of_countable (fun n : ℕ => n - 1)).comp measurable_fst
  exact hValue.prodMk (measurable_encode.comp (hCount.prodMk hTail))

theorem measurable_firstObservation {F : unitInterval × List unitInterval → ℝ≥0∞} (hF : Measurable F) :
    Measurable (firstObservation F) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const (hF.comp measurable_firstDatum)

theorem ae_injective (rate : ℝ≥0) :
    ∀ᵐ sample ∂PoissonCloud.law rate (volume : Measure unitInterval), Function.Injective sample.2 :=
  (measurePreserving_snd (μ := poissonMeasure rate)
    (ν := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).quasiMeasurePreserving.ae
      LCFSBusyLaw.uniform_ae_injective

/-- The selected-point kernel is exactly the joint kernel of the literal
minimum mark and the complete remaining finite pattern. Empty clouds
contribute zero to this first-arrival subprobability measure. -/
theorem chronological_first_kernel (rate : ℝ≥0)
    (F : unitInterval × List unitInterval → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ sample, firstObservation F sample ∂PoissonCloud.law rate (volume : Measure unitInterval)) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : unitInterval,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * (x : ℝ))) *
          ∫⁻ list, F (x, list) ∂law rate ((volume : Measure unitInterval).restrict (Set.Ioi x)) := by
  calc
    _ = ∫⁻ sample, PoissonCloudMecke.selectedSum (minTest F) sample
        ∂PoissonCloud.law rate (volume : Measure unitInterval) := by
      apply lintegral_congr_ae
      filter_upwards [ae_injective rate] with sample hi
      exact (selectedSum_eq_firstObservation F sample hi).symm
    _ = _ := first_point_kernel rate F hF

theorem le_first_iff (n : ℕ) (marks : ℕ → unitInterval) (x : unitInterval) :
    x ≤ LCFSFirstInterruption.first n marks ↔ ∀ i < n, x ≤ marks i := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; exact x.property.2
  | succ n ih =>
    rw [LCFSFirstInterruption.first, le_min_iff, ih]
    constructor
    · rintro ⟨hLast, hBefore⟩ i hi
      by_cases hIn : i < n
      · exact hBefore i hIn
      · have he : i = n := by omega
        subst i; exact hLast
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem first_value_eq (n : ℕ) (marks : ℕ → unitInterval) (hn : 0 < n) :
    LCFSFirstInterruption.first n marks = marks (minIndex n marks) := by
  apply le_antisymm
  · exact ((le_first_iff n marks (LCFSFirstInterruption.first n marks)).mp le_rfl)
      _ (minIndex_lt n marks hn)
  · exact (le_first_iff n marks _).mpr (minIndex_le n marks hn)

theorem firstDatum_value (sample : Cloud) (hn : 0 < sample.1) :
    (firstDatum sample).1 = LCFSFirstInterruption.observe sample :=
  (first_value_eq sample.1 sample.2 hn).symm

end ButterflyQueues.PoissonMinimum
