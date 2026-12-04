module
public import ButterflyQueues.QueueStateCoupling
public import ButterflyQueues.TwoSidedFifo

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.TailCoupling

/-- Restrict an all-time FIFO trajectory to arrivals after a cut. All older
jobs are represented by the finite initial clearance time. -/
theorem bilateral_departure_restriction (a d : ℤ → ℝ)
    (hRec : ∀ i, d (i + 1) = max (a (i + 1)) (d i) + 1)
    (cut : ℤ) (hFuture : ∀ n : ℕ, 0 ≤ a (cut + (n : ℤ))) (n : ℕ) :
    FifoInitialState.departure (fun k : ℕ => a (cut + (k : ℤ)))
      (max 0 (d (cut - 1))) n = d (cut + (n : ℤ)) := by
  induction n with
  | zero =>
      rw [FifoInitialState.departure_zero]
      have h := hRec (cut - 1)
      simp only [sub_add_cancel, Nat.cast_zero, add_zero] at h ⊢
      have hNonneg : 0 ≤ a cut := by simpa using hFuture 0
      rw [h, ← max_assoc, max_eq_left hNonneg]
  | succ n ih =>
      rw [FifoInitialState.departure_succ, ih]
      have hIndex : cut + ((n + 1 : ℕ) : ℤ) = cut + (n : ℤ) + 1 := by omega
      rw [hIndex, hRec]

/-- Initial packets are precisely a finite interval of old arrival labels.
This record retains their actual future departure times. -/
def bilateralInitial (d : ℤ → ℝ) (hMono : Monotone d) (first cut : ℤ)
    (hOrder : first ≤ cut) : InitialQueue where
  past := List.ofFn (fun i : Fin (cut - first).toNat => d (first + (i.val : ℤ)))
  clearance := max 0 (d (cut - 1))
  ordered := by
    intro i j hij
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    apply hMono
    have h : (i.val : ℤ) ≤ (j.val : ℤ) := Int.ofNat_le.mpr hij
    omega
  before := by
    intro i
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    apply le_trans (hMono ?_) (le_max_right _ _)
    have hi := i.isLt
    simp only [List.length_ofFn] at hi
    have hLen : ((cut - first).toNat : ℤ) = cut - first := Int.toNat_of_nonneg (by omega)
    omega

/-- The future output of the finite-initial queue is exactly the original
all-time output, including the initially present packets' departure prefix. -/
theorem bilateral_output_restriction (a d : ℤ → ℝ) (hMono : Monotone d)
    (hRec : ∀ i, d (i + 1) = max (a (i + 1)) (d i) + 1)
    (first cut : ℤ) (hOrder : first ≤ cut)
    (hFuture : ∀ n : ℕ, 0 ≤ a (cut + (n : ℤ))) (n : ℕ) :
    output (bilateralInitial d hMono first cut hOrder)
      (fun k : ℕ => a (cut + (k : ℤ))) n = d (first + (n : ℤ)) := by
  dsimp only [output, prepend, bilateralInitial]
  split_ifs with hn
  · simp only [List.getElem_ofFn]
  · simp only [List.length_ofFn] at hn ⊢
    rw [bilateral_departure_restriction a d hRec cut hFuture]
    have hLen : ((cut - first).toNat : ℤ) = cut - first := Int.toNat_of_nonneg (by omega)
    have hn' : (cut - first).toNat ≤ n := by omega
    congr 1
    rw [Int.ofNat_sub hn']
    omega

theorem loynes_departure_restriction (a : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable a) (cut : ℤ)
    (hFuture : ∀ n : ℕ, 0 ≤ a (cut + (n : ℤ))) (n : ℕ) :
    FifoInitialState.departure (fun k : ℕ => a (cut + (k : ℤ)))
      (max 0 (TwoSidedFifo.departure a (cut - 1))) n =
        TwoSidedFifo.departure a (cut + (n : ℤ)) :=
  bilateral_departure_restriction a (TwoSidedFifo.departure a)
    (TwoSidedFifo.departure_recursion a hStable) cut hFuture n

end ButterflyQueues.TailCoupling
