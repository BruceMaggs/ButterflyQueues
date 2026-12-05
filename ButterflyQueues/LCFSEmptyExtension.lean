module
public import ButterflyQueues.ConcreteLCFSFirstLevel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSEmptyExtension
open BilateralRenewal

/-- Attach an empty artificial past without changing any input observed
by an empty-start chronological queue. -/
def extend (gaps : Gaps) : Gaps := fun i => if 0 ≤ i then gaps i else 2

theorem positive (gaps : Gaps) (h : ∀ i, 0 < (gaps i : ℝ)) :
    ∀ i, 0 < (extend gaps i : ℝ) := by
  intro i
  by_cases hi : 0 ≤ i
  · simpa only [extend, ite_eq_left hi] using h i
  · norm_num [extend, hi]

theorem anchor_nat (gaps : Gaps) (n : ℕ) :
    BilateralRenewal.anchor (extend gaps) (n : ℤ) = BilateralRenewal.anchor gaps (n : ℤ) := by
  simp only [BilateralRenewal.anchor_nat]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [extend, ite_eq_left (Int.natCast_nonneg k)]

theorem anchor_nonneg (gaps : Gaps) (i : ℤ) (hi : 0 ≤ i) :
    BilateralRenewal.anchor (extend gaps) i = BilateralRenewal.anchor gaps i := by
  simpa only [Int.toNat_of_nonneg hi] using anchor_nat gaps i.toNat

theorem anchor_nonpos (gaps : Gaps) (i : ℤ) (hi : i ≤ 0) :
    BilateralRenewal.anchor (extend gaps) i = 2 * (i : ℝ) := by
  have hn : -(((-i).toNat : ℕ) : ℤ) = i := by omega
  rw [← hn, BilateralRenewal.anchor_neg_nat]
  simp only [extend, show ∀ k : ℕ, ¬0 ≤ (-1 - (k : ℤ)) from fun k => by omega,
    ite_false, NNReal.coe_ofNat, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem stable (gaps : Gaps) : TwoSidedFifo.BackwardStable (BilateralRenewal.anchor (extend gaps)) := by
  intro i
  apply tendsto_atBot.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (i : ℝ) - BilateralRenewal.anchor (extend gaps) i - b)
  filter_upwards [eventually_ge_atTop (N + i.toNat)] with n hn
  rw [TwoSidedFifo.pastSum_eq, anchor_nonpos gaps _ (by omega)]
  have hNi : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  push_cast
  linarith

theorem empty (gaps : Gaps) : TwoSidedFifo.waiting (BilateralRenewal.anchor (extend gaps)) 0 = 0 := by
  apply le_antisymm
  · apply ciSup_le
    intro n
    rw [TwoSidedFifo.pastSum_eq, BilateralRenewal.anchor_zero, anchor_nonpos gaps _ (by omega)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact TwoSidedFifo.waiting_nonneg _ (stable gaps) 0

theorem clears (gaps : Gaps)
    (h : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) i k) :
    ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor (extend gaps)) i k := by
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨k, hk⟩ := h i
    refine ⟨k, ?_⟩
    unfold LCFSSourcePaths.Clears at hk ⊢
    rwa [anchor_nonneg gaps i hi, anchor_nonneg gaps _ (by omega)]
  · refine ⟨0, ?_⟩
    unfold LCFSSourcePaths.Clears
    simp only [zero_add, Nat.cast_one]
    rw [BilateralRenewal.anchor_succ]
    norm_num [extend, hi]

theorem sourceSample_eq (gaps : Gaps) :
    LCFSTermination.sourceSample (extend gaps) = LCFSTermination.sourceSample gaps := by
  unfold LCFSTermination.sourceSample LCFSTermination.sourceTail
  have h : (fun k : ℕ => (extend gaps ((k : ℤ) + 1) : ℝ)) =
      (fun k : ℕ => (gaps ((k : ℤ) + 1) : ℝ)) := by
    funext k
    simp only [extend, ite_eq_left (show 0 ≤ (k : ℤ) + 1 by omega)]
  rw [h]
  simp only [extend, le_refl, ite_true]

theorem departure_eq (gaps : Gaps) :
    LCFSDepartureRanks.departure (extend gaps) = LCFSDepartureRanks.departure gaps := by
  unfold LCFSDepartureRanks.departure LCFSDepartureRanks.completed LCFSDepartureRanks.raw
  rw [sourceSample_eq]

/-- The physical empty-start FIFO/LCFS comparison needs no assumption
that the original two-sided queue happens to be empty at the start. -/
theorem fifo_le_departure (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) i k) (k : ℕ) :
    fifoDepartureTime (fun j : ℕ => (BilateralRenewal.anchor gaps (j : ℤ) : ArrivalTime)) k ≤
      LCFSDepartureRanks.departure gaps k := by
  have hFuture' : Tendsto (fun n : ℕ => BilateralRenewal.anchor (extend gaps) (n : ℤ)) atTop atTop := by
    simpa only [anchor_nat] using hFuture
  simpa only [anchor_nat, departure_eq] using
    LCFSDepartureRanks.fifo_le_departure (extend gaps) (positive gaps hGaps) hFuture'
      (stable gaps) (empty gaps) (clears gaps hClears) k
/-- A concrete queue instance for an arbitrary finite-start window of a
regular source. The original stationary queue may be busy at the window start. -/
def queue (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) i k)
    (offset : ℝ) (hOffset : 0 ≤ offset) :
    ConcreteLCFSFirstLevel.Queue
      (fun n : ℕ => (BilateralRenewal.anchor gaps (n : ℤ) + offset : ArrivalTime)) :=
  .active {
    gaps := extend gaps
    offset := offset
    offset_nonneg := hOffset
    positive := positive gaps hGaps
    future := by simpa only [anchor_nat] using hFuture
    stable := stable gaps
    empty := empty gaps
    clears := clears gaps hClears
    input_eq := fun n => by rw [anchor_nat]
  }

/-- The supplied instance uses the original chronological output;
the artificial past changes neither a completion nor its rank. -/
theorem output_queue (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) i k)
    (offset : ℝ) (hOffset : 0 ≤ offset) (k : ℕ) :
    ConcreteLCFSFirstLevel.output (queue gaps hGaps hFuture hClears offset hOffset) k =
      LCFSDepartureRanks.departure gaps k + (offset : ArrivalTime) := by
  change LCFSDepartureRanks.departure (extend gaps) k + (offset : ArrivalTime) = _
  rw [departure_eq]

theorem fifo_le_shifted_departure (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => BilateralRenewal.anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (BilateralRenewal.anchor gaps) i k)
    (offset : ℝ) (hOffset : 0 ≤ offset) (k : ℕ) :
    fifoDepartureTime (fun j : ℕ => (BilateralRenewal.anchor gaps (j : ℤ) + offset : ArrivalTime)) k ≤
      LCFSDepartureRanks.departure gaps k + (offset : ArrivalTime) := by
  rw [← output_queue gaps hGaps hFuture hClears offset hOffset k]
  exact ConcreteLCFSFirstLevel.fifo_le (queue gaps hGaps hFuture hClears offset hOffset) k
end ButterflyQueues.LCFSEmptyExtension
