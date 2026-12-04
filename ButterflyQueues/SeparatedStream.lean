module
public import ButterflyQueues.TwoSidedMerge

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section

namespace ButterflyQueues.TwoSidedMerge

def Separated (arrival : ℤ → ℝ) : Prop := ∀ i : ℤ, arrival i + 1 ≤ arrival (i + 1)

theorem separated_add_nat (arrival : ℤ → ℝ) (hSep : Separated arrival) (i : ℤ) (n : ℕ) :
    arrival i + (n : ℝ) ≤ arrival (i + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hSep (i + (n : ℤ))
    rw [show i + (n : ℤ) + 1 = i + ((n + 1 : ℕ) : ℤ) by omega] at h
    push_cast at h ⊢
    linarith

/-- Unit-separated integer-indexed events automatically form a regular
bilateral stream, without any stochastic or rate hypothesis. -/
def ofSeparated (arrival : ℤ → ℝ) (hSep : Separated arrival) : Stream := by
  have hMono : Monotone arrival := by
    apply monotone_int_of_le_succ
    intro i
    exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (hSep i)
  have hFuture : ∀ t : ℝ, ∃ i : ℤ, t < arrival i := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (t - arrival 0)
    have h := separated_add_nat arrival hSep 0 n
    refine ⟨(n : ℤ), ?_⟩
    rw [zero_add] at h
    linarith
  have hPast : ∀ t : ℝ, ∃ i : ℤ, arrival i < t := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (arrival 0 - t)
    have h := separated_add_nat arrival hSep (-(n : ℤ)) n
    rw [neg_add_cancel] at h
    exact ⟨-(n : ℤ), by linarith⟩
  refine ⟨arrival, hMono, ?_, hPast, hFuture⟩
  intro lo hi
  obtain ⟨past, hP⟩ := hPast lo
  obtain ⟨future, hF⟩ := hFuture hi
  apply (Set.finite_Icc past future).subset
  intro i hI
  constructor
  · by_contra h
    have hLe := hMono (show i ≤ past by omega)
    have hLo := hI.1
    linarith
  · by_contra h
    have hLe := hMono (show future ≤ i by omega)
    have hHi := hI.2
    linarith

end ButterflyQueues.TwoSidedMerge
