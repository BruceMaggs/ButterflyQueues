module
public import ButterflyQueues.SelectionRelabel
public import ButterflyQueues.BilateralRates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ButterflyQueues.BilateralSelection

/-- A recurrent routing subsequence of a regular stream is regular. Unlike
unit-service output, its consecutive events need not be one unit apart. -/
def selectedStream (stream : TwoSidedMerge.Stream) (marks : ℤ → Bool) (port : Bool)
    (hRec : Recurs marks port) : TwoSidedMerge.Stream where
  time i := stream.time (index marks port i)
  ordered := stream.ordered.comp (index_strictMono marks port hRec).monotone
  locallyFinite lo hi := Set.Finite.preimage (index_strictMono marks port hRec).injective.injOn
    (stream.locallyFinite lo hi)
  past t := by
    obtain ⟨j, hj⟩ := stream.past t
    obtain ⟨n, hn, hnj⟩ := hRec.2.exists_gt j.natAbs
    obtain ⟨i, hi⟩ := index_surjective marks port (-1 - (n : ℤ)) hn
    refine ⟨i, ?_⟩
    rw [hi]
    exact (stream.ordered (by omega : -1 - (n : ℤ) ≤ j)).trans_lt hj
  future t := by
    obtain ⟨j, hj⟩ := stream.future t
    obtain ⟨n, hn, hnj⟩ := hRec.1.exists_gt j.toNat
    obtain ⟨i, hi⟩ := index_surjective marks port (n : ℤ) hn
    refine ⟨i, ?_⟩
    rw [hi]
    exact hj.trans_le (stream.ordered (by omega : j ≤ (n : ℤ)))

theorem selected_past_average (stream : TwoSidedMerge.Stream) (marks : ℤ → Bool) (port : Bool)
    (mean frequency : ℝ) (hPositive : 0 < frequency)
    (hArrival : ∀ i : ℤ, Tendsto (fun n : ℕ => stream.time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean))) (hRec : Recurs marks port)
    (hDensity : Tendsto (fun n => (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℝ) /
      (n : ℝ)) atTop (𝓝 frequency)) (i : ℤ) :
    Tendsto (fun n : ℕ => (selectedStream stream marks port hRec).time (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-(mean * frequency⁻¹))) := by
  apply BilateralRates.past_average _ (selectedStream stream marks port hRec).ordered _ _ i
  have hSelect := selectedArrival_average (fun n : ℕ => stream.time (-1 - (n : ℤ)))
    (fun k => marks (-1 - (k : ℤ)) = port) (-mean) frequency hPositive (hArrival (-1)) hDensity
  change Tendsto (fun n : ℕ => stream.time (index marks port (-1 - (n : ℤ))) / (n : ℝ)) _ _
  simpa only [index_negSucc, neg_mul] using hSelect

end ButterflyQueues.BilateralSelection
