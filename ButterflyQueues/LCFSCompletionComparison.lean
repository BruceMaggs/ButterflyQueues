module
public import ButterflyQueues.FifoLCFSPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSCompletionComparison
open BilateralRenewal LCFSContinuingExplorer LCFSPacketParser

theorem prefix_population_le (arrival : ℤ → ℝ) (N : ℕ) (T : ℝ)
    (ha : ∀ j < N, arrival (j : ℤ) ≤ T) :
    (((List.range N).filter (fun j : ℕ => decide
      (T < TwoSidedFifo.departure arrival (j : ℤ)))).length : ℝ≥0∞) ≤
      FifoLCFSPopulation.population arrival T := by
  classical
  rw [← LCFSPhysicalPopulation.sum_range_indicator]
  let S := (Finset.range N).image (fun j : ℕ => (j : ℤ))
  calc
    _ = ∑ j ∈ S, if arrival j ≤ T ∧ T < TwoSidedFifo.departure arrival j
          then (1 : ℝ≥0∞) else 0 := by
      rw [Finset.sum_image (g := fun j : ℕ => (j : ℤ))]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [ha j (Finset.mem_range.mp hj), true_and]
      · intro a ha b hb hab
        dsimp only at hab
        exact_mod_cast hab
    _ ≤ _ := sum_le_tsum S

/-- FIFO has completed at least as many jobs as the actual chronological
LCFS-PR explorer at every observation cut. Routing may therefore use
chronological completion ranks rather than packet identities. -/
theorem completed_count_le (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1)
    (i : ℤ) (hi : LCFSStationaryStack.Bracket gaps T i) :
    ((List.range (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1).filter
      (fun j : ℕ => decide (LCFSSourcePaths.departure (anchor gaps) (j : ℤ) ≤ T))).length ≤
    ((List.range (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1).filter
      (fun j : ℕ => decide (TwoSidedFifo.departure (anchor gaps) (j : ℤ) ≤ T))).length := by
  classical
  let N := (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1
  have hp := (prefix_population_le (anchor gaps) N T (fun j hj =>
    (LCFSPopulationCut.arrival_before_cut_iff gaps n T hBefore hAfter j).mpr hj)).trans
      (FifoLCFSPopulation.population_le_lcfs hStable hi)
  have hCurrent := LCFSPopulationCut.current_length_prefix gaps hGaps hStable hEmpty
    hClears n T hBefore hAfter
  rw [hCurrent] at hp
  have hCounts : ((List.range N).filter (fun j : ℕ => decide
      (T < TwoSidedFifo.departure (anchor gaps) (j : ℤ)))).length ≤
      ((List.range N).filter (fun j : ℕ => decide
      (T < LCFSSourcePaths.departure (anchor gaps) (j : ℤ)))).length := by
    exact_mod_cast hp
  have hF := (List.range N).length_eq_length_filter_add
    (fun j : ℕ => decide (T < TwoSidedFifo.departure (anchor gaps) (j : ℤ)))
  have hL := (List.range N).length_eq_length_filter_add
    (fun j : ℕ => decide (T < LCFSSourcePaths.departure (anchor gaps) (j : ℤ)))
  simp only [← decide_not, not_lt, List.length_range] at hF hL
  change ((List.range N).filter _).length ≤ ((List.range N).filter _).length
  omega

theorem fifo_from_empty (gaps : Gaps)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0) (k : ℕ) :
    TwoSidedFifo.departure (anchor gaps) (k : ℤ) =
      fifoDeparture (fun j : ℕ => anchor gaps (j : ℤ)) k := by
  induction k with
  | zero => simp [TwoSidedFifo.departure, hEmpty, fifoDeparture_zero, anchor_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, TwoSidedFifo.departure_recursion _ hStable,
      fifoDeparture_succ, ih]
    simp only [Nat.cast_add, Nat.cast_one]

theorem fifo_departure_le_of_count (arrival : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable arrival) (N k : ℕ) (T : ℝ)
    (hCount : k < ((List.range N).filter (fun j : ℕ => decide
      (TwoSidedFifo.departure arrival (j : ℤ) ≤ T))).length) :
    TwoSidedFifo.departure arrival (k : ℤ) ≤ T := by
  classical
  by_contra hNot
  have hSubset : ((List.range N).filter (fun j : ℕ => decide
      (TwoSidedFifo.departure arrival (j : ℤ) ≤ T))) ⊆ List.range k := by
    intro j hj
    have hjT := (List.mem_filter.mp hj).2
    simp only [decide_eq_true_eq] at hjT
    apply List.mem_range.mpr
    by_contra hjk
    have hkj : k ≤ j := by omega
    have hd := FifoLCFSPopulation.departure_spacing arrival hStable (j : ℤ) (j - k)
    rw [show (j : ℤ) - ((j - k : ℕ) : ℤ) = (k : ℤ) by omega] at hd
    have hNonneg : (0 : ℝ) ≤ (j - k : ℕ) := Nat.cast_nonneg _
    exact hNot (by linarith)
  have hBound := (List.nodup_range.filter _).length_le_of_subset hSubset
  simp only [List.length_range] at hBound
  omega

/-- Every actual finite chronological completion prefix of LCFS gives
an earlier FIFO departure of the same completion rank, from an empty
queue on the identical arrival sequence. The index is a completion rank,
not the identity of the LCFS packet. -/
theorem fifo_rank_le_cut (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hEmpty : TwoSidedFifo.waiting (anchor gaps) 0 = 0)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (n : ℕ) (T : ℝ)
    (hBefore : ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1.2.1 ≤ T)
    (hAfter : T < (next ((next^[n]) (LCFSTermination.sourceSample gaps))).1.1.2.1)
    (i : ℤ) (hi : LCFSStationaryStack.Bracket gaps T i) (k : ℕ)
    (hDone : k <
      ((List.range (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1).filter
        (fun j : ℕ => decide (LCFSSourcePaths.departure (anchor gaps) (j : ℤ) ≤ T))).length) :
    fifoDeparture (fun j : ℕ => anchor gaps (j : ℤ)) k ≤ T := by
  rw [← fifo_from_empty gaps hStable hEmpty]
  apply fifo_departure_le_of_count (anchor gaps) hStable
    (ofHistory ((next^[n]) (LCFSTermination.sourceSample gaps)).1.1).1 k T
  exact hDone.trans_le (completed_count_le gaps hGaps hStable hEmpty hClears n T hBefore hAfter i hi)
end ButterflyQueues.LCFSCompletionComparison
