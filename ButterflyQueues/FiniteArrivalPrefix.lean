module
public import ButterflyQueues.RandomInitialQueue

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology

namespace ButterflyQueues.FiniteArrivalPrefix
open TailCoupling

noncomputable def insertionIndex (t : ℝ) (a : ℕ → ℝ) : ℕ := Nat.nth (fun n => t ≤ a n) 0

noncomputable def insert (t : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < insertionIndex t a then a n
  else if n = insertionIndex t a then t else a (n - 1)

theorem insert_tail (t : ℝ) (a : ℕ → ℝ) :
    drop (insert t a) (insertionIndex t a + 1) = drop a (insertionIndex t a) := by
  funext n
  dsimp only [drop, insert]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1

theorem insert_equivalent (t : ℝ) (a : ℕ → ℝ) : Equivalent (insert t a) a :=
  ⟨insertionIndex t a + 1, insertionIndex t a, insert_tail t a⟩

theorem average_equivalent (a b : ℕ → ℝ) (h : Equivalent a b) (mean : ℝ)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 mean) := by
  obtain ⟨i, j, hij⟩ := h
  have hShift := BilateralRates.average_sub (fun n => a (n + i)) mean
    (BilateralRates.average_add a mean hMean i) j
  apply hShift.congr'
  filter_upwards [eventually_ge_atTop j] with n hn
  have hTail := congrFun hij (n - j)
  have hIndex : n - j + j = n := Nat.sub_add_cancel hn
  dsimp only [drop] at hTail
  rw [hIndex] at hTail
  change a (n - j + i) / (n : ℝ) = b n / (n : ℝ)
  rw [hTail]

theorem insert_monotone (t : ℝ) (a : ℕ → ℝ) (ha : Monotone a)
    (hUnbounded : ∀ r : ℝ, ∃ n, r ≤ a n) : Monotone (insert t a) := by
  classical
  have hExists := hUnbounded t
  have hIndex : insertionIndex t a = Nat.find hExists := Nat.nth_zero_of_exists hExists
  have hAt : t ≤ a (insertionIndex t a) := by rw [hIndex]; exact Nat.find_spec hExists
  have hBefore : ∀ n < insertionIndex t a, a n < t := by
    intro n hn
    rw [hIndex] at hn
    exact lt_of_not_ge (Nat.find_min hExists hn)
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n < insertionIndex t a
  · by_cases hn' : n + 1 < insertionIndex t a
    · simp only [insert, ite_eq_left hn, ite_eq_left hn']
      exact ha (Nat.le_succ n)
    · have hEq : n + 1 = insertionIndex t a := by omega
      simp only [insert, ite_eq_left hn, ite_eq_right hn', ite_eq_left hEq]
      exact (hBefore n hn).le
  · by_cases hEq : n = insertionIndex t a
    · subst n
      simpa only [insert, lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.add_one_ne_self, Nat.lt_succ_self, Nat.not_succ_lt_self] using hAt
    · have hn' : ¬n + 1 < insertionIndex t a := by omega
      have hEq' : n + 1 ≠ insertionIndex t a := by omega
      simp only [insert, ite_eq_right hn, ite_eq_right hEq, ite_eq_right hn', ite_eq_right hEq']
      exact ha (by omega)

noncomputable def insertMany (times : ℕ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, a => a
  | k + 1, a => insert (times k) (insertMany times k a)

theorem prefix_equivalent (times : ℕ → ℝ) (k : ℕ) (a : ℕ → ℝ) : Equivalent (insertMany times k a) a := by
  induction k with
  | zero => exact equivalent_refl a
  | succ k ih => exact equivalent_trans (insert_equivalent _ _) ih

theorem prefix_average (times : ℕ → ℝ) (k : ℕ) (a : ℕ → ℝ) (mean : ℝ)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n => insertMany times k a n / (n : ℝ)) atTop (𝓝 mean) :=
  average_equivalent a _ (equivalent_symm (prefix_equivalent times k a)) mean hMean

theorem prefix_monotone (times : ℕ → ℝ) (k : ℕ) (a : ℕ → ℝ) (ha : Monotone a)
    (mean : ℝ) (hPositive : 0 < mean)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) : Monotone (insertMany times k a) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
      apply insert_monotone _ _ ih
      exact unbounded_of_average _ mean hPositive (prefix_average times k a mean hMean)

theorem measurable_insert {Ω : Type*} [MeasurableSpace Ω] (t : Ω → ℝ) (a : Ω → ℕ → ℝ)
    (ht : Measurable t) (ha : ∀ n, Measurable (fun ω => a ω n)) (n : ℕ) :
    Measurable (fun ω => insert (t ω) (a ω) n) := by
  have hIndex := BilateralSelection.measurable_nth (fun ω k => t ω ≤ a ω k)
    (fun k => measurableSet_le ht (ha k)) 0
  apply Measurable.ite (measurableSet_lt measurable_const hIndex) (ha n)
  exact Measurable.ite (measurableSet_eq_fun measurable_const hIndex) ht (ha (n - 1))

theorem measurable_prefix {Ω : Type*} [MeasurableSpace Ω] (times a : Ω → ℕ → ℝ)
    (ht : ∀ k, Measurable (fun ω => times ω k)) (ha : ∀ n, Measurable (fun ω => a ω n))
    (k n : ℕ) : Measurable (fun ω => insertMany (times ω) k (a ω) n) := by
  induction k generalizing n with
  | zero => exact ha n
  | succ k ih => exact measurable_insert _ _ (ht k) (fun j => ih j) n

noncomputable def initialArrivals (initial : InitialQueue) (a : ℕ → ℝ) : ℕ → ℝ :=
  insertMany (fun k => initial.past[k]?.getD 0) initial.past.length a

theorem measurable_initialArrivals {Ω : Type*} [MeasurableSpace Ω]
    (initial : Ω → InitialQueue) (hInitial : Measurable initial)
    (a : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n)) (n : ℕ) :
    Measurable (fun ω => initialArrivals (initial ω) (a ω) n) :=
  measurable_nat_eval _ (fun k => measurable_prefix _ _
    (fun j => (InitialQueue.measurable_past j).comp hInitial) ha k n)
    _ (InitialQueue.measurable_length.comp hInitial)

end ButterflyQueues.FiniteArrivalPrefix
