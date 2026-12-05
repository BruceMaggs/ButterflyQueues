module
public import ButterflyQueues.PoissonPayloadRemaining
public import ButterflyQueues.LCFSPayloadServiceKernel
public import Mathlib.Data.List.FinRange

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PoissonPatternRemoval
open PoissonPattern
local instance : Inhabited unitInterval := ⟨0⟩

theorem fin_swap_val {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 1)) :
    ((Equiv.swap 0 i) j).val = Equiv.swap 0 i.val j.val := by
  classical
  by_cases h0 : j = 0
  · subst j; simp
  by_cases hi : j = i
  · subst j; simp
  have h0v : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hiv : j.val ≠ i.val := fun h => hi (Fin.ext h)
  simp only [Equiv.swap_apply_of_ne_of_ne h0 hi, Equiv.swap_apply_of_ne_of_ne h0v hiv]

/-- Removing any used mark preserves every other used mark, up to the
irrelevant labels introduced by swapping the selected coordinate to zero. -/
theorem encode_perm_selected {E : Type*} (n i : ℕ) (hi : i < n) (marks : ℕ → E) :
    (List.Perm (encode (n, marks))
      (marks i :: encode (n - 1, PoissonCloudMecke.remove i marks))) := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    let chosen : Fin (n + 1) := ⟨i, hi⟩
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 chosen
    have hPerm := σ.ofFn_comp_perm (fun j : Fin (n + 1) => marks j.val)
    have hList : List.ofFn (fun j : Fin (n + 1) => marks (σ j).val) =
        marks i :: encode (n, PoissonCloudMecke.remove i marks) := by
      simp only [σ, fin_swap_val]
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Equiv.swap_apply_left]
      rfl
    change (List.ofFn (fun j : Fin (n + 1) => marks (σ j).val)).Perm
      (List.ofFn (fun j : Fin (n + 1) => marks j.val)) at hPerm
    rw [hList] at hPerm
    exact hPerm.symm

theorem encode_length {E : Type*} (sample : ℕ × (ℕ → E)) :
    (encode sample).length = sample.1 := List.length_ofFn

theorem firstDatum_perm {P : Type*} [MeasurableSpace P] [Inhabited P]
    (sample : PoissonPayloadKernel.Cloud P) (hn : 0 < sample.1) :
    List.Perm (encode sample)
      ((PoissonPayloadKernel.firstDatum sample).1 :: (PoissonPayloadKernel.firstDatum sample).2) :=
  encode_perm_selected sample.1 _
    (PoissonMinimum.minIndex_lt sample.1 (PoissonPayloadKernel.times sample.2) hn) sample.2

/-- A symmetric observable of the whole marked pattern decomposes into
completion or its earliest marked point and the full remaining pattern.
Payload labels need not be chronologically ordered. -/
theorem symmetric_first_kernel {P : Type*} [MeasurableSpace P] [Inhabited P]
    (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : List (PoissonPayloadKernel.Mark P) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ left right, List.Perm left right → F left = F right) :
    (∫⁻ sample, F (encode sample) ∂PoissonPayloadRemaining.cloudLaw rate a ν) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F [] +
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : PoissonPayloadKernel.Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, F (x :: list) ∂law rate (PoissonPayloadRemaining.remaining x.1 ν)
            ∂PoissonPayloadRemaining.remaining a ν := by
  let test : PoissonPayloadRemaining.Event P → ℝ≥0∞ :=
    Sum.elim (fun _ => F []) (fun pair => F (pair.1 :: pair.2))
  have hTest : Measurable test :=
    Measurable.sumElim measurable_const (hF.comp FiniteListSpace.measurable_cons)
  have hValue (sample : PoissonPayloadKernel.Cloud P) :
      test (PoissonPayloadRemaining.firstEvent sample) = F (encode sample) := by
    by_cases hz : sample.1 = 0
    · simp only [PoissonPayloadRemaining.firstEvent, hz, ↓reduceIte, test, Sum.elim_inl]
      have he : encode sample = [] := by
        apply List.length_eq_zero_iff.mp
        rw [encode_length, hz]
      rw [he]
    · simp only [PoissonPayloadRemaining.firstEvent, hz, ↓reduceIte, test, Sum.elim_inr]
      exact (hSym _ _ (firstDatum_perm sample (by omega))).symm
  calc
    _ = ∫⁻ sample, test (PoissonPayloadRemaining.firstEvent sample)
        ∂PoissonPayloadRemaining.cloudLaw rate a ν := lintegral_congr (fun sample => (hValue sample).symm)
    _ = _ := PoissonPayloadRemaining.first_event_kernel rate a ha ν test hTest

def countTest {E : Type*} (n : ℕ) (F : List E → ℝ≥0∞) : List E → ℝ≥0∞ :=
  {list : List E | list.length = n}.indicator F

theorem measurable_countTest {E : Type*} [MeasurableSpace E] [Inhabited E]
    (n : ℕ) {F : List E → ℝ≥0∞} (hF : Measurable F) : Measurable (countTest n F) :=
  hF.indicator (measurableSet_eq_fun FiniteListSpace.measurable_length measurable_const)

theorem countTest_symmetric {E : Type*} (n : ℕ) (F : List E → ℝ≥0∞)
    (hSym : ∀ left right, List.Perm left right → F left = F right)
    (left right : List E) (hp : List.Perm left right) :
    countTest n F left = countTest n F right := by
  simp only [countTest, Set.indicator_apply, Set.mem_ofPred_eq, hp.length_eq, hSym left right hp]

theorem countTest_cons {E : Type*} (n : ℕ) (F : List E → ℝ≥0∞) (x : E) (list : List E) :
    countTest (n + 1) F (x :: list) = countTest n (fun rest => F (x :: rest)) list := by
  simp only [countTest, Set.indicator_apply, Set.mem_ofPred_eq, List.length_cons,
    Nat.add_right_cancel_iff]

/-- Fixed child-count recurrence for the whole marked Poisson pattern.
It reduces n+1 direct children to n while retaining all payloads. -/
theorem symmetric_count_succ_kernel {P : Type*} [MeasurableSpace P] [Inhabited P]
    (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : List (PoissonPayloadKernel.Mark P) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ left right, List.Perm left right → F left = F right) (n : ℕ) :
    (∫⁻ sample, countTest (n + 1) F (encode sample) ∂PoissonPayloadRemaining.cloudLaw rate a ν) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : PoissonPayloadKernel.Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, countTest n (fun rest => F (x :: rest)) list
            ∂law rate (PoissonPayloadRemaining.remaining x.1 ν)
              ∂PoissonPayloadRemaining.remaining a ν := by
  have h := symmetric_first_kernel rate a ha ν (countTest (n + 1) F)
    (measurable_countTest _ hF) (countTest_symmetric _ F hSym)
  have hEmpty : countTest (n + 1) F [] = 0 := by simp [countTest]
  simpa only [hEmpty, mul_zero, zero_add, countTest_cons] using h

theorem symmetric_count_zero_kernel {P : Type*} [MeasurableSpace P] [Inhabited P]
    (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : List (PoissonPayloadKernel.Mark P) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ left right, List.Perm left right → F left = F right) :
    (∫⁻ sample, countTest 0 F (encode sample) ∂PoissonPayloadRemaining.cloudLaw rate a ν) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F [] := by
  have h := symmetric_first_kernel rate a ha ν (countTest 0 F)
    (measurable_countTest _ hF) (countTest_symmetric _ F hSym)
  simpa [countTest] using h

theorem remaining_encoded_law {P : Type*} [MeasurableSpace P] [Inhabited P]
    (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) (ν : Measure P) [IsProbabilityMeasure ν] :
    (PoissonPayloadRemaining.cloudLaw rate a ν).map encode =
      law rate (PoissonPayloadRemaining.remaining a ν) := by
  have := PoissonRemainingKernel.normalized_probability a ha
  have : IsProbabilityMeasure (PoissonPayloadRemaining.normalized a ν) := by
    unfold PoissonPayloadRemaining.normalized
    infer_instance
  have : IsFiniteMeasure (PoissonPayloadRemaining.remaining a ν) := by
    unfold PoissonPayloadRemaining.remaining
    infer_instance
  rw [PoissonPayloadRemaining.cloudLaw, encoded_cloud_law,
    PoissonPayloadRemaining.normalized_eq_smul a ha ν, PoissonPatternScale.law_smul]
  congr 1
  exact mul_inv_cancel_right₀ (ne_of_gt (PoissonRemainingKernel.length_pos a ha)) rate

theorem pattern_count_zero {P : Type*} [MeasurableSpace P] [Inhabited P]
    (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : List (PoissonPayloadKernel.Mark P) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ left right, List.Perm left right → F left = F right) :
    (∫⁻ list, countTest 0 F list ∂law rate (PoissonPayloadRemaining.remaining a ν)) =
      ENNReal.ofReal (Real.exp (-(rate : ℝ) * (1 - (a : ℝ)))) * F [] := by
  rw [← remaining_encoded_law rate a ha ν,
    lintegral_map (measurable_countTest 0 hF) measurable_encode]
  exact symmetric_count_zero_kernel rate a ha ν F hF hSym

theorem pattern_count_succ {P : Type*} [MeasurableSpace P] [Inhabited P]
    (rate : ℝ≥0) (a : unitInterval) (ha : a < 1) (ν : Measure P) [IsProbabilityMeasure ν]
    (F : List (PoissonPayloadKernel.Mark P) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ left right, List.Perm left right → F left = F right) (n : ℕ) :
    (∫⁻ list, countTest (n + 1) F list ∂law rate (PoissonPayloadRemaining.remaining a ν)) =
      ENNReal.ofReal (rate : ℝ) * ∫⁻ x : PoissonPayloadKernel.Mark P,
        ENNReal.ofReal (Real.exp (-(rate : ℝ) * ((x.1 : ℝ) - (a : ℝ)))) *
          ∫⁻ list, countTest n (fun rest => F (x :: rest)) list
            ∂law rate (PoissonPayloadRemaining.remaining x.1 ν)
              ∂PoissonPayloadRemaining.remaining a ν := by
  rw [← remaining_encoded_law rate a ha ν,
    lintegral_map (measurable_countTest (n + 1) hF) measurable_encode]
  exact symmetric_count_succ_kernel rate a ha ν F hF hSym n

/-- Fixed-count full-pattern recurrence driven by the genuine exponential
clock. It is suitable for induction on the number of parent interruptions. -/
theorem pattern_count_succ_source {P : Type*} [MeasurableSpace P] [Inhabited P]
    {rate : ℝ≥0} (hr : 0 < rate) (a : unitInterval) (ha : a < 1)
    (ν : Measure P) [IsProbabilityMeasure ν]
    (F : List (PoissonPayloadKernel.Mark P) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ left right, List.Perm left right → F left = F right) (n : ℕ) :
    (∫⁻ list, countTest (n + 1) F list ∂law rate (PoissonPayloadRemaining.remaining a ν)) =
      ∫⁻ gap, LCFSPayloadServiceKernel.payloadIntegral rate ν
        (fun pair => countTest n (fun rest => F (pair.1 :: rest)) pair.2)
          (LCFSArrivalClock.mark a gap)
            ∂(expMeasure (rate : ℝ)).restrict (Set.Iio (1 - (a : ℝ))) := by
  rw [pattern_count_succ rate a ha ν F hF hSym n]
  have hTest : Measurable (fun pair : PoissonPayloadKernel.Mark P × List (PoissonPayloadKernel.Mark P) =>
      countTest n (fun rest => F (pair.1 :: rest)) pair.2) :=
    (hF.comp FiniteListSpace.measurable_cons).indicator
      (measurableSet_eq_fun (FiniteListSpace.measurable_length.comp measurable_snd) measurable_const)
  exact (LCFSPayloadServiceKernel.arrival_integral hr a ν _ hTest).symm

end ButterflyQueues.PoissonPatternRemoval
