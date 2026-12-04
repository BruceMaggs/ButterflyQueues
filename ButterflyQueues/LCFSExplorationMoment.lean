module
public import ButterflyQueues.LCFSOffspring
public import Mathlib.Probability.Independence.Integration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators Topology

namespace ButterflyQueues.LCFSExplorationMoment

def remaining (offspring : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => if remaining offspring n = 0 then 0 else remaining offspring n - 1 + offspring n

def active (offspring : ℕ → ℕ) (n : ℕ) : ℝ := if remaining offspring n = 0 then 0 else 1

def served (offspring : ℕ → ℕ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, active offspring k

theorem remaining_congr (n : ℕ) (a b : ℕ → ℕ) (h : ∀ k < n, a k = b k) : remaining a n = remaining b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [remaining, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem measurable_remaining (n : ℕ) : Measurable (fun offspring : ℕ → ℕ => remaining offspring n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      exact Measurable.ite (measurableSet_eq_fun ih measurable_const) measurable_const
        (((measurable_of_countable (fun k : ℕ => k - 1)).comp ih).add (measurable_pi_apply n))

theorem measurable_active (n : ℕ) : Measurable (fun offspring : ℕ → ℕ => active offspring n) :=
  Measurable.ite (measurableSet_eq_fun (measurable_remaining n) measurable_const) measurable_const measurable_const

theorem active_nonnegative (offspring : ℕ → ℕ) (n : ℕ) : 0 ≤ active offspring n := by
  unfold active
  split_ifs <;> norm_num

theorem active_norm_le_one (offspring : ℕ → ℕ) (n : ℕ) : ‖active offspring n‖ ≤ 1 := by
  unfold active
  split_ifs <;> norm_num

theorem remaining_real_succ (offspring : ℕ → ℕ) (n : ℕ) :
    (remaining offspring (n + 1) : ℝ) = (remaining offspring n : ℝ) - active offspring n +
      active offspring n * (offspring n : ℝ) := by
  by_cases h : remaining offspring n = 0
  · simp only [remaining, h, ↓reduceIte, active, Nat.cast_zero, sub_zero, zero_mul, zero_add]
  · have hPos : 1 ≤ remaining offspring n := by omega
    simp only [remaining, h, ↓reduceIte, active, Nat.cast_add, Nat.cast_sub hPos, Nat.cast_one, one_mul]

abbrev Sample := ℤ → ℕ

def coordinates (sample : Sample) : ℕ → ℕ := fun n => sample (n : ℤ)

theorem measurable_coordinates : Measurable coordinates :=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (n : ℤ))

def extend (n : ℕ) (past : (i : (Finset.range n : Finset ℕ)) → ℕ) (k : ℕ) : ℕ :=
  if h : k < n then past ⟨k, Finset.mem_range.mpr h⟩ else 0

theorem active_independent (rate : ℝ≥0) (n : ℕ) :
    IndepFun (fun sample : Sample => active (coordinates sample) n)
      (fun sample : Sample => (sample (n : ℤ) : ℝ)) (QueueInput.inputLaw (poissonMeasure rate)) := by
  have hAll : iIndepFun (fun i : ℤ => fun sample : Sample => sample i)
      (QueueInput.inputLaw (poissonMeasure rate)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hNat : iIndepFun (fun i : ℕ => fun sample : Sample => sample (i : ℤ))
      (QueueInput.inputLaw (poissonMeasure rate)) :=
    iIndepFun.precomp (g := fun i : ℕ => (i : ℤ)) Int.ofNat_injective hAll
  have hDisjoint : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
  have hp := hNat.indepFun_finset (Finset.range n) {n} hDisjoint (fun i => measurable_pi_apply (i : ℤ))
  have hComp := hp.comp
    (measurable_of_countable (fun past : (i : (Finset.range n : Finset ℕ)) → ℕ => active (extend n past) n))
    (measurable_of_countable (fun point : (i : ({n} : Finset ℕ)) → ℕ => (point ⟨n, by simp⟩ : ℝ)))
  have hEq (sample : Sample) :
      active (extend n (fun i : (Finset.range n : Finset ℕ) => sample (i.val : ℤ))) n =
        active (coordinates sample) n := by
    unfold active
    rw [remaining_congr n _ (coordinates sample) (fun k hk => by simp only [extend, hk, ↓reduceDIte, coordinates])]
  apply hComp.congr
  · exact Eventually.of_forall hEq
  · exact Eventually.of_forall (fun _ => rfl)

theorem active_integrable (rate : ℝ≥0) (n : ℕ) :
    Integrable (fun sample : Sample => active (coordinates sample) n) (QueueInput.inputLaw (poissonMeasure rate)) :=
  (integrable_const 1).mono' ((measurable_active n).comp measurable_coordinates).aestronglyMeasurable
    (Eventually.of_forall (fun sample => active_norm_le_one (coordinates sample) n))

theorem coordinate_integrable (rate : ℝ≥0) (n : ℕ) :
    Integrable (fun sample : Sample => (sample (n : ℤ) : ℝ)) (QueueInput.inputLaw (poissonMeasure rate)) :=
  (QueueInput.coordinate_preserving (poissonMeasure rate) (n : ℤ)).integrable_comp_of_integrable
    (LCFSOffspring.poisson_first_moment_integrable rate)

theorem coordinate_mean (rate : ℝ≥0) (n : ℕ) :
    (∫ sample : Sample, (sample (n : ℤ) : ℝ) ∂QueueInput.inputLaw (poissonMeasure rate)) = (rate : ℝ) := by
  have h := QueueInput.observable_law (poissonMeasure rate) (fun k : ℕ => (k : ℝ))
    (measurable_of_countable _) (n : ℤ)
  exact h.integral_eq.trans (LCFSOffspring.poisson_first_moment rate)

theorem remaining_integrable_and_balance (rate : ℝ≥0) (n : ℕ) :
    Integrable (fun sample : Sample => (remaining (coordinates sample) n : ℝ))
      (QueueInput.inputLaw (poissonMeasure rate)) ∧
    (∫ sample : Sample, (remaining (coordinates sample) n : ℝ) ∂QueueInput.inputLaw (poissonMeasure rate)) +
      (1 - (rate : ℝ)) * ∑ k ∈ Finset.range n,
        (∫ sample : Sample, active (coordinates sample) k ∂QueueInput.inputLaw (poissonMeasure rate)) = 1 := by
  induction n with
  | zero => constructor <;> simp only [remaining, Nat.cast_one, Finset.sum_range_zero, mul_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul] <;> exact integrable_const 1
  | succ n ih =>
      let μ := QueueInput.inputLaw (poissonMeasure rate)
      let r := fun sample : Sample => (remaining (coordinates sample) n : ℝ)
      let a := fun sample : Sample => active (coordinates sample) n
      let k := fun sample : Sample => (sample (n : ℤ) : ℝ)
      have ha : Integrable a μ := active_integrable rate n
      have hk : Integrable k μ := coordinate_integrable rate n
      have hIndep : IndepFun a k μ := active_independent rate n
      have hProd : Integrable (a * k) μ := hIndep.integrable_mul ha hk
      have hr : Integrable r μ := ih.1
      have hNext : (fun sample : Sample => (remaining (coordinates sample) (n + 1) : ℝ)) = r - a + a * k := by
        funext sample
        exact remaining_real_succ (coordinates sample) n
      have hInt : Integrable (fun sample : Sample => (remaining (coordinates sample) (n + 1) : ℝ)) μ := by
        rw [hNext]
        exact (hr.sub ha).add hProd
      refine ⟨hInt, ?_⟩
      rw [hNext, integral_add' (hr.sub ha) hProd, integral_sub' hr ha,
        hIndep.integral_mul_eq_mul_integral ha.aestronglyMeasurable hk.aestronglyMeasurable,
        Finset.sum_range_succ]
      have hkMean : (∫ sample, k sample ∂μ) = (rate : ℝ) := coordinate_mean rate n
      rw [hkMean]
      have hOld : (∫ sample, r sample ∂μ) + (1 - (rate : ℝ)) * ∑ k ∈ Finset.range n,
        (∫ sample : Sample, active (coordinates sample) k ∂μ) = 1 := ih.2
      change _ + (1 - (rate : ℝ)) * (_ + ∫ sample, a sample ∂μ) = 1
      nlinarith [hOld]

theorem truncated_mean_bound (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) (n : ℕ) :
    (∫ sample : Sample, served (coordinates sample) n ∂QueueInput.inputLaw (poissonMeasure rate)) ≤
      1 / (1 - (rate : ℝ)) := by
  have h := remaining_integrable_and_balance rate n
  have hNonneg : 0 ≤ ∫ sample : Sample, (remaining (coordinates sample) n : ℝ)
      ∂QueueInput.inputLaw (poissonMeasure rate) := integral_nonneg (fun _ => Nat.cast_nonneg _)
  change (∫ sample : Sample, ∑ k ∈ Finset.range n, active (coordinates sample) k
    ∂QueueInput.inputLaw (poissonMeasure rate)) ≤ _
  rw [integral_finsetSum _ (fun k _ => active_integrable rate k)]
  apply (le_div_iff₀ (sub_pos.mpr hRate)).mpr
  nlinarith [h.2]

theorem remaining_to_stop (offspring : ℕ → ℕ) (h : LCFSOffspring.Finite offspring)
    (n : ℕ) (hn : n ≤ LCFSOffspring.stop offspring) :
    remaining offspring n = (LCFSOffspring.pending offspring n).toNat := by
  obtain ⟨hPos, hEnd, hBefore⟩ := LCFSOffspring.stop_spec offspring h
  induction n with
  | zero => simp [remaining, LCFSOffspring.pending_zero]
  | succ n ih =>
      have hPrevious := ih (by omega)
      have hStrict := hBefore n (by omega)
      have hR : remaining offspring n ≠ 0 := by rw [hPrevious]; omega
      have hNext : 0 ≤ LCFSOffspring.pending offspring (n + 1) := by
        by_cases hEq : n + 1 = LCFSOffspring.stop offspring
        · rw [hEq, hEnd]
        · exact (hBefore (n + 1) (by omega)).le
      rw [remaining, ite_eq_right hR, hPrevious]
      have hStep := LCFSOffspring.pending_succ offspring n
      omega

theorem remaining_after_stop (offspring : ℕ → ℕ) (h : LCFSOffspring.Finite offspring)
    (n : ℕ) (hn : LCFSOffspring.stop offspring ≤ n) : remaining offspring n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
      rw [Nat.add_zero, remaining_to_stop offspring h _ le_rfl, (LCFSOffspring.stop_spec offspring h).2.1]
      rfl
  | succ k ih =>
      have hPrev := ih (by omega)
      change (if remaining offspring (LCFSOffspring.stop offspring + k) = 0 then 0 else _) = 0
      rw [hPrev, ite_eq_left rfl]

theorem active_before_stop (offspring : ℕ → ℕ) (h : LCFSOffspring.Finite offspring) (n : ℕ) :
    active offspring n = if n < LCFSOffspring.stop offspring then 1 else 0 := by
  by_cases hn : n < LCFSOffspring.stop offspring
  · have hR := remaining_to_stop offspring h n hn.le
    have hP := (LCFSOffspring.stop_spec offspring h).2.2 n hn
    have hNonzero : remaining offspring n ≠ 0 := by rw [hR]; omega
    simp only [active, hNonzero, hn, ↓reduceIte]
  · simp only [active, remaining_after_stop offspring h n (by omega), hn, ↓reduceIte]

theorem served_eq_min (offspring : ℕ → ℕ) (h : LCFSOffspring.Finite offspring) (n : ℕ) :
    served offspring n = (min n (LCFSOffspring.stop offspring) : ℕ) := by
  induction n with
  | zero => simp [served]
  | succ n ih =>
      change (∑ k ∈ Finset.range (n + 1), active offspring k) = _
      rw [Finset.sum_range_succ]
      change served offspring n + active offspring n = _
      rw [ih, active_before_stop offspring h n]
      by_cases hn : n < LCFSOffspring.stop offspring
      · rw [ite_eq_left hn, min_eq_left hn.le, min_eq_left (by omega)]
        push_cast
        rfl
      · rw [ite_eq_right hn, min_eq_right (by omega), min_eq_right (by omega), add_zero]

theorem measurable_served (n : ℕ) : Measurable (fun offspring : ℕ → ℕ => served offspring n) :=
  Finset.measurable_sum _ (fun k _ => measurable_active k)

theorem served_monotone (offspring : ℕ → ℕ) : Monotone (served offspring) := by
  apply monotone_nat_of_le_succ
  intro n
  change (∑ k ∈ Finset.range n, active offspring k) ≤ _
  rw [served, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (active_nonnegative offspring n)

theorem stop_lintegral_bound (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    (∫⁻ sample : Sample, ENNReal.ofReal (LCFSOffspring.stop (coordinates sample) : ℝ)
      ∂QueueInput.inputLaw (poissonMeasure rate)) ≤ ENNReal.ofReal (1 / (1 - (rate : ℝ))) := by
  let μ := QueueInput.inputLaw (poissonMeasure rate)
  have hSup : (fun sample : Sample => ENNReal.ofReal (LCFSOffspring.stop (coordinates sample) : ℝ)) =ᵐ[μ]
      fun sample => ⨆ n : ℕ, ENNReal.ofReal (served (coordinates sample) n) := by
    filter_upwards [LCFSOffspring.ae_finite rate hRate] with sample hs
    change LCFSOffspring.Finite (coordinates sample) at hs
    apply le_antisymm
    · apply le_iSup_of_le (LCFSOffspring.stop (coordinates sample))
      rw [served_eq_min _ hs, min_self]
    · apply iSup_le
      intro n
      rw [served_eq_min _ hs]
      exact ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (min_le_right _ _))
  rw [lintegral_congr_ae hSup, lintegral_iSup]
  · apply iSup_le
    intro n
    have hInt : Integrable (fun sample : Sample => served (coordinates sample) n) μ :=
      integrable_finsetSum _ (fun k _ => active_integrable rate k)
    have hNonneg : 0 ≤ᵐ[μ] (fun sample : Sample => served (coordinates sample) n) :=
      Eventually.of_forall (fun sample => Finset.sum_nonneg (fun k _ => active_nonnegative _ k))
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
    exact ENNReal.ofReal_le_ofReal (truncated_mean_bound rate hRate n)
  · intro n
    exact ((measurable_served n).comp measurable_coordinates).ennreal_ofReal
  · intro m n hmn sample
    exact ENNReal.ofReal_le_ofReal (served_monotone (coordinates sample) hmn)

theorem stop_integrable (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    Integrable (fun sample : Sample => (LCFSOffspring.stop (coordinates sample) : ℝ))
      (QueueInput.inputLaw (poissonMeasure rate)) := by
  have hm : Measurable (fun sample : Sample => (LCFSOffspring.stop (coordinates sample) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (LCFSOffspring.measurable_stop.comp measurable_coordinates)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ sample : Sample, ‖(LCFSOffspring.stop (coordinates sample) : ℝ)‖ₑ
    ∂QueueInput.inputLaw (poissonMeasure rate)) < ⊤
  simp_rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _)]
  exact lt_of_le_of_lt (stop_lintegral_bound rate hRate) ENNReal.ofReal_lt_top

end ButterflyQueues.LCFSExplorationMoment
