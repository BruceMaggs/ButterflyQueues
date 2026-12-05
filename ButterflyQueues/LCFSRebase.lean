module
public import ButterflyQueues.LCFSShiftedWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSRebase
open BilateralRenewal LCFSResidualStack LCFSPastReset

def rebase (gaps : Gaps) (root : ℤ) : Gaps := fun j => gaps (j + root)

theorem anchor_eq (gaps : Gaps) (root : ℤ) :
    anchor (rebase gaps root) = fun j => anchor gaps (j + root) + -(anchor gaps root) := by
  funext j
  change anchor (fun j => gaps (j + root)) j = _
  simpa only [sub_eq_add_neg] using anchor_relabel gaps root j

theorem stable (gaps : Gaps) (hStable : TwoSidedFifo.BackwardStable (anchor gaps)) (root : ℤ) :
    TwoSidedFifo.BackwardStable (anchor (rebase gaps root)) := by
  intro i
  have hEq : Loynes.pastSum (TwoSidedFifo.increment (anchor (rebase gaps root))) i =
      Loynes.pastSum (TwoSidedFifo.increment (anchor gaps)) (i + root) := by
    funext n
    rw [TwoSidedFifo.pastSum_eq, TwoSidedFifo.pastSum_eq, anchor_eq]
    dsimp only
    have hi : i - (n : ℤ) + root = i + root - (n : ℤ) := by omega
    rw [hi]
    ring
  rw [hEq]
  exact hStable (i + root)

theorem waiting_eq (gaps : Gaps) (root i : ℤ) :
    TwoSidedFifo.waiting (anchor (rebase gaps root)) i = TwoSidedFifo.waiting (anchor gaps) (i + root) := by
  rw [anchor_eq, TwoSidedFifo.waiting_translate, TwoSidedFifo.waiting_relabel]

theorem clears (gaps : Gaps) (hClears : ∀ i : ℤ, ∃ n, LCFSSourcePaths.Clears (anchor gaps) i n) (root : ℤ) :
    ∀ i : ℤ, ∃ n, LCFSSourcePaths.Clears (anchor (rebase gaps root)) i n := by
  intro i
  obtain ⟨n, hn⟩ := hClears (i + root)
  refine ⟨n, ?_⟩
  unfold LCFSSourcePaths.Clears at hn ⊢
  rw [anchor_eq]
  dsimp only
  have hi : i + ((n + 1 : ℕ) : ℤ) + root = i + root + ((n + 1 : ℕ) : ℤ) := by omega
  rw [hi]
  linarith

theorem current_eq (gaps : Gaps) (root i : ℤ) (T : ℝ) (hBracket : LCFSStationaryStack.Bracket gaps T i) :
    LCFSStationaryStack.current (rebase gaps root) (T - anchor gaps root) = LCFSStationaryStack.current gaps T := by
  have hi : (i - root) + root = i := by omega
  have hiNext : (i - root + 1) + root = i + 1 := by omega
  have hNew : LCFSStationaryStack.Bracket (rebase gaps root) (T - anchor gaps root) (i - root) := by
    unfold LCFSStationaryStack.Bracket
    rw [anchor_eq]
    dsimp only
    rw [hi, hiNext]
    constructor <;> linarith [hBracket.1, hBracket.2]
  rw [LCFSStationaryStack.current_eq hNew, LCFSStationaryStack.current_eq hBracket,
    anchor_eq, stack_translate, stack_relabel]
  dsimp only
  rw [hi]
  congr 2
  ring

theorem future (gaps : Gaps)
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop) (root : ℤ) :
    Filter.Tendsto (fun n : ℕ => anchor (rebase gaps root) (n : ℤ)) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hFuture.eventually (Filter.eventually_ge_atTop (b + anchor gaps root)))
  filter_upwards [Filter.eventually_ge_atTop (N + (-root).toNat)] with n hn
  have hOffset : -root ≤ (((-root).toNat : ℕ) : ℤ) := by omega
  have hIndex : (N : ℤ) ≤ (n : ℤ) + root := by omega
  have hAnchor := anchor_monotone gaps hIndex
  have hBase := hN N le_rfl
  rw [anchor_eq]
  dsimp only
  linarith

theorem records_rebase (gaps : Gaps) (root : ℤ) :
    LCFSSourcePaths.records (rebase gaps root, 0) = LCFSSourcePaths.records (gaps, anchor gaps root) := by
  have hPoint (i : ℤ) :
      (anchor (rebase gaps root) i - 0, LCFSSourcePaths.departure (anchor (rebase gaps root)) i - 0) =
      (anchor gaps (i + root) - anchor gaps root, LCFSSourcePaths.departure (anchor gaps) (i + root) - anchor gaps root) := by
    rw [anchor_eq, LCFSSourcePaths.departure_translate, LCFSSourcePaths.departure_relabel]
    dsimp only
    congr 1 <;> ring
  unfold LCFSSourcePaths.records
  simp_rw [hPoint]
  exact (Measure.sum_comp_equiv (Equiv.addRight root)
    (fun i : ℤ => Measure.dirac (anchor gaps i - anchor gaps root,
      LCFSSourcePaths.departure (anchor gaps) i - anchor gaps root)))

theorem centered_departures (gaps : Gaps) (root : ℤ) (T : ℝ) :
    QuasiReversibleNode.centered (T - anchor gaps root)
      (LCFSCycles.departureProcess (LCFSSourcePaths.records (rebase gaps root, 0))) =
    QuasiReversibleNode.centered T (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))) := by
  rw [records_rebase]
  have hp : LCFSSourcePaths.records (gaps, anchor gaps root) =
      LCFSCycles.moveOrigin (anchor gaps root) (LCFSSourcePaths.records (gaps, 0)) := by
    simpa only [zero_add] using LCFSSourcePaths.records_phase gaps 0 (anchor gaps root)
  rw [hp, ConcreteLCFSNode.departure_centered]
  unfold QuasiReversibleNode.centered
  rw [Measure.map_map (show Measurable (fun s : ℝ => s - (T - anchor gaps root)) from measurable_id.sub_const _)
    (show Measurable (fun s : ℝ => s - anchor gaps root) from measurable_id.sub_const _)]
  congr 1
  funext t
  dsimp only [Function.comp_apply]
  ring

/-- Exact future-departure reconstruction at an arbitrary regular
observation of the two-sided source. The required empty root is selected
from the finite past; emptiness at the observation origin is not assumed. -/
theorem eventually_reconstruct_at_bracket (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Filter.Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) Filter.atTop Filter.atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (T : ℝ) (i : ℤ) (hBracket : LCFSStationaryStack.Bracket gaps T i)
    (hInterior : LCFSRegularTrace.Interior (LCFSStationaryStack.current gaps T)) :
    ∃ M : ℝ, 0 < M ∧ ∀ H : ℝ≥0, M ≤ (H : ℝ) →
      LCFSFiniteReconstruction.windowState H
        (QuasiReversibleNode.centered T (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0)))) =
        LCFSStationaryStack.current gaps T := by
  let root := i - (distance (anchor gaps) i : ℤ)
  have hRoot : TwoSidedFifo.waiting (anchor gaps) root = 0 := distance_spec _ hStable i
  have hRootBefore : anchor gaps root ≤ T :=
    (anchor_monotone gaps (show root ≤ i by dsimp only [root]; omega)).trans hBracket.1
  have hState := current_eq gaps root i T hBracket
  have hRootNew : TwoSidedFifo.waiting (anchor (rebase gaps root)) 0 = 0 := by
    rw [waiting_eq, zero_add]; exact hRoot
  obtain ⟨M, hM, hReconstruct⟩ := LCFSShiftedWindows.eventually_reconstruct (rebase gaps root)
    (fun j => hGaps (j + root)) (future gaps hFuture root) (stable gaps hStable root)
    hRootNew (clears gaps hClears root) (T - anchor gaps root) (sub_nonneg.mpr hRootBefore)
    (by rw [hState]; exact hInterior)
  refine ⟨M, hM, ?_⟩
  intro H hH
  have h := hReconstruct H hH
  rwa [centered_departures, hState] at h
end ButterflyQueues.LCFSRebase