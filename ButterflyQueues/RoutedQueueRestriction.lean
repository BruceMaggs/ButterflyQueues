module
public import ButterflyQueues.StationaryQueueWorkload
public import ButterflyQueues.BilateralMergeRestriction

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace ButterflyQueues.RoutedQueueRestriction
open TailCoupling TwoSidedMerge

noncomputable def positive (a : Stream) : ℕ → ℝ :=
  fun n => a.time (timeCut a.time 0 + (n : ℤ))

noncomputable def positiveMarks (a : Stream) (marks : ℤ → Bool) : ℕ → Bool :=
  fun n => marks (timeCut a.time 0 + (n : ℤ))

noncomputable def selected (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port) : Stream :=
  StationaryButterflyStep.selectedArrivalStream a marks port hRec

theorem selected_cut (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port) :
    timeCut (selected a marks port hRec).time 0 =
      BilateralSelection.relabelOffset marks port (timeCut a.time 0) := by
  let c := timeCut a.time 0
  let q := BilateralSelection.relabelOffset marks port c
  let m := StationaryRouting.shift marks c
  have hNew := BilateralSelection.recurs_shift marks port c hRec
  have hZero := BilateralSelection.index_shift marks port c hRec hNew 0
  have hPrev := BilateralSelection.index_shift marks port c hRec hNew (-1)
  have hNonneg : 0 ≤ BilateralSelection.index m port 0 := by
    change 0 ≤ BilateralSelection.index m port ((0 : ℕ) : ℤ)
    rw [BilateralSelection.index_nat]
    omega
  have hNeg : BilateralSelection.index m port (-1) < 0 := by
    change BilateralSelection.index m port (-1 - ((0 : ℕ) : ℤ)) < 0
    rw [BilateralSelection.index_negSucc]
    omega
  have hFirst : 0 < (selected a marks port hRec).time q := by
    apply (timeCut_spec a 0 _).mpr
    change c ≤ BilateralSelection.index marks port q
    change BilateralSelection.index m port 0 + c = BilateralSelection.index marks port (0 + q) at hZero
    simp only [zero_add] at hZero
    omega
  have hOld : (selected a marks port hRec).time (q - 1) ≤ 0 := by
    apply le_of_not_gt
    intro h
    have hIndex := (timeCut_spec a 0 _).mp h
    change c ≤ BilateralSelection.index marks port (q - 1) at hIndex
    change BilateralSelection.index m port (-1) + c = BilateralSelection.index marks port (-1 + q) at hPrev
    have he : -1 + q = q - 1 := by omega
    rw [he] at hPrev
    omega
  have hCut := (timeCut_spec (selected a marks port hRec) 0 q).mp hFirst
  have hPrevCut : ¬ timeCut (selected a marks port hRec).time 0 ≤ q - 1 := by
    intro h
    exact not_lt_of_ge hOld ((timeCut_spec (selected a marks port hRec) 0 _).mpr h)
  change timeCut (selected a marks port hRec).time 0 = q
  omega

theorem positiveMarks_shift (a : Stream) (marks : ℤ → Bool) (n : ℕ) :
    positiveMarks a marks n = StationaryRouting.shift marks (timeCut a.time 0) (n : ℤ) := by
  dsimp only [positiveMarks, StationaryRouting.shift]
  congr 1
  omega

theorem selected_positive (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port) (n : ℕ) :
    positive a (Nat.nth (fun k => positiveMarks a marks k = port) n) =
      positive (selected a marks port hRec) n := by
  let c := timeCut a.time 0
  let m := StationaryRouting.shift marks c
  have hPred : (fun k => positiveMarks a marks k = port) = (fun k : ℕ => m (k : ℤ) = port) := by
    funext k
    rw [positiveMarks_shift]
  have hIndex := BilateralSelection.index_shift marks port c hRec
    (BilateralSelection.recurs_shift marks port c hRec) (n : ℤ)
  rw [BilateralSelection.index_nat] at hIndex
  dsimp only [positive]
  rw [hPred, selected_cut]
  change a.time (c + (Nat.nth (fun k : ℕ => m (k : ℤ) = port) n : ℤ)) =
    a.time (BilateralSelection.index marks port
      (BilateralSelection.relabelOffset marks port c + (n : ℤ)))
  congr 1
  have h := hIndex
  change (Nat.nth (fun k : ℕ => m (k : ℤ) = port) n : ℤ) + c =
    BilateralSelection.index marks port ((n : ℤ) + BilateralSelection.relabelOffset marks port c) at h
  simpa only [add_comm] using h

noncomputable def departureStream (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hStable : RoutedFifo.Stable a.time marks port)
    (hRec : BilateralSelection.Recurs marks port) : Stream :=
  ofSeparated (RoutedFifo.selectedDeparture a.time marks port)
    (RoutedFifo.separated_selectedDeparture a.time marks port
      (fun i => Loynes.pastSum_bounded _ i (hStable i)) hRec)

theorem release (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hStable : RoutedFifo.Stable a.time marks port)
    (hRec : BilateralSelection.Recurs marks port) (i : ℤ) :
    (selected a marks port hRec).time i + 1 ≤ (departureStream a marks port hStable hRec).time i := by
  have h := RoutedFifo.waiting_nonneg a.time marks port hStable (BilateralSelection.index marks port i)
  change a.time (BilateralSelection.index marks port i) + 1 ≤
    a.time (BilateralSelection.index marks port i) +
      RoutedFifo.waiting a.time marks port (BilateralSelection.index marks port i) + 1
  linarith

noncomputable def initial (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hStable : RoutedFifo.Stable a.time marks port)
    (hRec : BilateralSelection.Recurs marks port) : InitialQueue :=
  initialAtZero (selected a marks port hRec) (departureStream a marks port hStable hRec)
    (release a marks port hStable hRec)

theorem output_restriction (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hStable : RoutedFifo.Stable a.time marks port)
    (hRec : BilateralSelection.Recurs marks port) (n : ℕ) :
    output (initial a marks port hStable hRec)
      (fun k => positive a (Nat.nth (fun i => positiveMarks a marks i = port) k)) n =
        positive (departureStream a marks port hStable hRec) n := by
  have hArrivals : (fun k => positive a (Nat.nth (fun i => positiveMarks a marks i = port) k)) =
      positive (selected a marks port hRec) := funext (selected_positive a marks port hRec)
  rw [hArrivals]
  exact output_initialAtZero (selected a marks port hRec) (departureStream a marks port hStable hRec)
    (release a marks port hStable hRec)
    (RoutedFifo.selectedDeparture_recursion a.time marks port a.ordered hStable hRec) n

theorem workload_restriction (a : Stream) (marks : ℤ → Bool) (port : Bool)
    (hStable : RoutedFifo.Stable a.time marks port)
    (hRec : BilateralSelection.Recurs marks port) (t : ℝ) (ht : 0 ≤ t) :
    TailCoupling.queueWorkload
      (fun k => positive a (Nat.nth (fun i => positiveMarks a marks i = port) k))
      (initial a marks port hStable hRec).clearance t =
        bilateralWorkload (selected a marks port hRec).time
          (RoutedFifo.selectedDeparture a.time marks port) t := by
  have hArrivals : (fun k => positive a (Nat.nth (fun i => positiveMarks a marks i = port) k)) =
      positive (selected a marks port hRec) := funext (selected_positive a marks port hRec)
  rw [hArrivals]
  exact finite_workload_eq_bilateral (selected a marks port hRec)
    (RoutedFifo.selectedDeparture a.time marks port)
    (departureStream a marks port hStable hRec).ordered
    (RoutedFifo.selectedDeparture_recursion a.time marks port a.ordered hStable hRec) t ht

end ButterflyQueues.RoutedQueueRestriction
