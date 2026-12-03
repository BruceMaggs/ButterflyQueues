module
public import ButterflyQueues.Merge
public import ButterflyQueues.Loynes
public import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false
@[expose] public section
open Filter
open scoped Topology

namespace ButterflyQueues

theorem mergeArrivals_coe (a b : ℕ → ℝ) (n : ℕ) :
    mergeArrivals (fun i => (a i : WithTop ℝ)) (fun i => (b i : WithTop ℝ)) n =
      ((mergeArrivals a b n : ℝ) : WithTop ℝ) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
      rw [mergeArrivals_succ, mergeArrivals_succ]
      have hA : arrivalTail (fun i => (a i : WithTop ℝ)) =
          fun i => ((arrivalTail a i : ℝ) : WithTop ℝ) := by funext i; simp
      have hB : arrivalTail (fun i => (b i : WithTop ℝ)) =
          fun i => ((arrivalTail b i : ℝ) : WithTop ℝ) := by funext i; simp
      rw [hA, hB, ih (arrivalTail a) b, ih a (arrivalTail b)]
      simp

private theorem tail_mono (a : ℕ → ℝ) (h : Monotone a) : Monotone (arrivalTail a) := by
  intro i j hij
  simpa only [arrivalTail_apply] using h (Nat.add_le_add_right hij 1)

theorem min_le_mergeArrivals (a b : ℕ → ℝ) (i j : ℕ) :
    min (a i) (b j) ≤ mergeArrivals a b (i + j) := by
  induction i generalizing a b with
  | zero =>
      induction j generalizing b with
      | zero => simp
      | succ j ih =>
          simp only [Nat.zero_add, mergeArrivals_succ]
          have h := ih (arrivalTail b)
          simp only [Nat.zero_add, arrivalTail_apply] at h
          exact h.trans (le_max_right _ _)
  | succ i ih =>
      rw [show i + 1 + j = (i + j) + 1 by omega, mergeArrivals_succ]
      have h := ih (arrivalTail a) b
      simp only [arrivalTail_apply] at h
      exact h.trans (le_max_left _ _)

theorem mergeArrivals_le_left (a b : ℕ → ℝ) (ha : Monotone a) (n : ℕ) :
    mergeArrivals a b n ≤ a n := by
  induction n generalizing a b with
  | zero => rw [mergeArrivals_zero]; exact min_le_left _ _
  | succ n ih =>
      rw [mergeArrivals_succ]
      have h := ih (arrivalTail a) b (tail_mono a ha)
      rw [arrivalTail_apply] at h
      exact max_le h
        ((ih a (arrivalTail b) ha).trans (ha (Nat.le_succ n)))

theorem mergeArrivals_le_right (a b : ℕ → ℝ) (hb : Monotone b) (n : ℕ) :
    mergeArrivals a b n ≤ b n := by
  rw [mergeArrivals_comm]
  exact mergeArrivals_le_left b a hb n

theorem mergeArrivals_le_max (a b : ℕ → ℝ) (ha : Monotone a) (hb : Monotone b)
    (i j : ℕ) : mergeArrivals a b (i + j + 1) ≤ max (a i) (b j) := by
  suffices h : ∀ n (a b : ℕ → ℝ), Monotone a → Monotone b →
      ∀ i j, n = i + j + 1 → mergeArrivals a b n ≤ max (a i) (b j) by
    exact h _ a b ha hb i j rfl
  intro n
  induction n with
  | zero => intro a b ha hb i j h; omega
  | succ n ih =>
      intro a b ha hb i j h
      rw [mergeArrivals_succ]
      apply max_le
      · cases i with
        | zero =>
            have hn : n = j := by omega
            subst n
            exact (mergeArrivals_le_right _ b hb j).trans (le_max_right _ _)
        | succ i =>
            have hBound := ih (arrivalTail a) b (tail_mono a ha) hb i j (by omega)
            simpa only [arrivalTail_apply] using hBound
      · cases j with
        | zero =>
            have hn : n = i := by omega
            subst n
            exact (mergeArrivals_le_left a _ ha i).trans (le_max_left _ _)
        | succ j =>
            have hBound := ih a (arrivalTail b) ha (tail_mono b hb) i j (by omega)
            simpa only [arrivalTail_apply] using hBound

theorem scaledArrival_average (arrival : ℕ → ℝ) (mean fraction : ℝ)
    (hFraction : 0 < fraction)
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n : ℕ => arrival ⌊fraction * (n : ℝ)⌋₊ / (n : ℝ))
      atTop (𝓝 (mean * fraction)) := by
  have hIndex := tendsto_nat_floor_mul_atTop fraction hFraction
  have hRatio := (tendsto_nat_floor_mul_div_atTop hFraction.le).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hProduct := (hMean.comp hIndex).mul hRatio
  apply hProduct.congr'
  filter_upwards [hIndex.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- The rates of chronological streams add, even when the streams are
dependent. In mean-gap form the merged limit is the harmonic combination. -/
theorem mergeArrivals_average (left right : ℕ → ℝ) (a b : ℝ)
    (hLeft : Monotone left) (hRight : Monotone right) (ha : 0 < a) (hb : 0 < b)
    (hA : Tendsto (fun n => left n / (n : ℝ)) atTop (𝓝 a))
    (hB : Tendsto (fun n => right n / (n : ℝ)) atTop (𝓝 b)) :
    Tendsto (fun n => mergeArrivals left right n / (n : ℝ))
      atTop (𝓝 (a * b / (a + b))) := by
  let q := b / (a + b)
  let r := a / (a + b)
  have hq : 0 < q := div_pos hb (add_pos ha hb)
  have hr : 0 < r := div_pos ha (add_pos ha hb)
  have hSum : q + r = 1 := by
    dsimp [q, r]
    rw [← add_div, add_comm b a, div_self (add_pos ha hb).ne']
  let I := fun n : ℕ => ⌊q * (n : ℝ)⌋₊
  let J := fun n : ℕ => ⌊r * (n : ℝ)⌋₊
  have hIndices : ∀ n, I n + J n ≤ n ∧ n ≤ I n + J n + 1 := by
    intro n
    have hQ := Nat.floor_le (mul_nonneg hq.le (Nat.cast_nonneg n))
    have hR := Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg n))
    have hQ' := Nat.lt_floor_add_one (q * (n : ℝ))
    have hR' := Nat.lt_floor_add_one (r * (n : ℝ))
    have hIdentity : q * (n : ℝ) + r * (n : ℝ) = (n : ℝ) := by
      rw [← add_mul, hSum, one_mul]
    constructor
    · have h : (I n : ℝ) + (J n : ℝ) ≤ (n : ℝ) := by dsimp [I, J]; linarith
      exact_mod_cast h
    · have h : (n : ℝ) < (I n : ℝ) + (J n : ℝ) + 2 := by dsimp [I, J]; linarith
      have hNat : n < I n + J n + 2 := by exact_mod_cast h
      omega
  have hFirst := scaledArrival_average left a q hq hA
  have hSecond := scaledArrival_average right b r hr hB
  have hFirstMean : a * q = a * b / (a + b) := by dsimp [q]; rw [mul_div_assoc]
  have hSecondMean : b * r = a * b / (a + b) := by
    dsimp [r]; rw [← mul_div_assoc, mul_comm b a]
  rw [hFirstMean] at hFirst
  rw [hSecondMean] at hSecond
  have hMin := hFirst.min hSecond
  have hMax := hFirst.max hSecond
  simp only [min_self] at hMin
  simp only [max_self] at hMax
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hMin hMax
  · intro n
    change min (left (I n) / (n : ℝ)) (right (J n) / (n : ℝ)) ≤
      mergeArrivals left right n / (n : ℝ)
    rw [min_div_div_right (Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact (min_le_mergeArrivals left right (I n) (J n)).trans
      (mergeArrivals_monotone left right hLeft hRight (hIndices n).1)
  · intro n
    change mergeArrivals left right n / (n : ℝ) ≤
      max (left (I n) / (n : ℝ)) (right (J n) / (n : ℝ))
    rw [max_div_div_right (Nat.cast_nonneg n)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact (mergeArrivals_monotone left right hLeft hRight (hIndices n).2).trans
      (mergeArrivals_le_max left right hLeft hRight (I n) (J n))

end ButterflyQueues
