module
public import ButterflyQueues.LCFSOrderedOutput
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSReplayTails
open BilateralRenewal FiniteCountingWindows

def stream (gaps : Gaps) (first : ℤ) : ℕ → ℝ :=
  fun k => LCFSOrderedOutput.time (LCFSRebase.rebase gaps first) k + anchor gaps first

theorem measurable_stream (first : ℤ) (k : ℕ) : Measurable (fun gaps => stream gaps first k) := by
  have hRebase : Measurable (fun gaps : Gaps => LCFSRebase.rebase gaps first) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + first))
  exact ((LCFSOrderedOutput.measurable_time k).comp hRebase).add (measurable_anchor first)

theorem monotone (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (first : ℤ) :
    Monotone (stream gaps first) :=
  (LCFSOrderedOutput.time_monotone (LCFSRebase.rebase gaps first)
    (fun i => hGaps (i + first)) (LCFSRebase.future gaps hFuture first)
    (LCFSRebase.clears gaps hClears first)).add_const _

theorem future (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (first : ℤ) :
    Tendsto (stream gaps first) atTop atTop := by
  have ht := LCFSOrderedOutput.time_future (LCFSRebase.rebase gaps first)
    (fun i => hGaps (i + first)) (LCFSRebase.future gaps hFuture first)
    (LCFSRebase.clears gaps hClears first)
  apply tendsto_atTop.2
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b - anchor gaps first))] with n hn
  dsimp only [stream]
  linarith

/-- Ordered chronological completions and physical replay have the
same point measure on the original absolute clock. -/
theorem points_eq (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (first : ℤ) :
    natMeasure (stream gaps first) = LCFSEmptyDepartures.replay (anchor gaps) first := by
  rw [LCFSEmptyDepartures.replay_eq_nat gaps first,
    ← LCFSOrderedOutput.points_eq (LCFSRebase.rebase gaps first)
      (fun i => hGaps (i + first)) (LCFSRebase.future gaps hFuture first)
      (LCFSRebase.clears gaps hClears first)]
  unfold natMeasure stream
  rw [Measure.map_sum (show Measurable (fun t : ℝ => t + anchor gaps first) from
    measurable_id.add measurable_const).aemeasurable]
  simp only [Measure.map_dirac]

/-- Empty replays begun before the same genuine reset have identical
chronological output tails, with a finite rank shift. This is the exact
stream interface used by downstream FIFO merge and routing coupling. -/
theorem equivalent_at_empty (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k)
    (root : ℤ) (hEmpty : TwoSidedFifo.waiting (anchor gaps) root = 0)
    (first second : ℤ) (hFirst : first ≤ root) (hSecond : second ≤ root) :
    TailCoupling.Equivalent (stream gaps first) (stream gaps second) := by
  apply OrderedNatPoints.equivalent_of_future_eq
    (monotone gaps hGaps hFuture hClears first) (monotone gaps hGaps hFuture hClears second)
    (future gaps hGaps hFuture hClears first) (future gaps hGaps hFuture hClears second) (anchor gaps root)
  rw [points_eq gaps hGaps hFuture hClears first, points_eq gaps hGaps hFuture hClears second,
    LCFSEmptyDepartures.restrict_after_empty (anchor gaps) hStable root hEmpty first hFirst,
    LCFSEmptyDepartures.restrict_after_empty (anchor gaps) hStable root hEmpty second hSecond]

theorem eventually_equivalent (gaps : Gaps) (hGaps : ∀ i, 0 < (gaps i : ℝ))
    (hFuture : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps))
    (hClears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) (i : ℤ) :
    ∃ root : ℤ, root ≤ i ∧ ∀ first second : ℤ, first ≤ root → second ≤ root →
      TailCoupling.Equivalent (stream gaps first) (stream gaps second) := by
  obtain ⟨n, hn⟩ := LCFSPastReset.exists_past_empty (anchor gaps) hStable i
  exact ⟨i - (n : ℤ), by omega, fun first second hFirst hSecond =>
    equivalent_at_empty gaps hGaps hFuture hStable hClears _ hn first second hFirst hSecond⟩
end ButterflyQueues.LCFSReplayTails
