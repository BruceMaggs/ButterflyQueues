module
public import ButterflyQueues.MeasurableMerge
public import ButterflyQueues.StreamTimeCut

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology

namespace ButterflyQueues.TailCoupling

def RankPartition (a b : ℕ → ℤ) (base : ℤ) : Prop :=
  (∀ i j, a i ≠ b j) ∧ ∀ r, base ≤ r ↔ (∃ n, a n = r) ∨ ∃ n, b n = r

theorem partition_min (a b : ℕ → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (base : ℤ) (h : RankPartition a b base) : min (a 0) (b 0) = base := by
  have hA := (h.2 (a 0)).mpr (Or.inl ⟨0, rfl⟩)
  have hB := (h.2 (b 0)).mpr (Or.inr ⟨0, rfl⟩)
  apply le_antisymm
  · rcases (h.2 base).mp le_rfl with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact (min_le_left _ _).trans ((ha.monotone (Nat.zero_le n)).trans_eq hn)
    · exact (min_le_right _ _).trans ((hb.monotone (Nat.zero_le n)).trans_eq hn)
  · exact le_min hA hB

theorem partition_tail_left (a b : ℕ → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (base : ℤ) (h : RankPartition a b base) (hHead : a 0 ≤ b 0) :
    RankPartition (arrivalTail a) b (base + 1) := by
  have hFirst : a 0 = base := by simpa only [min_eq_left hHead] using partition_min a b ha hb base h
  have hOtherBound := (h.2 (b 0)).mpr (Or.inr ⟨0, rfl⟩)
  have hOtherNe := h.1 0 0
  have hOther : base < b 0 := by omega
  constructor
  · intro i j
    simpa only [arrivalTail_apply] using h.1 (i + 1) j
  · intro r
    constructor
    · intro hr
      rcases (h.2 r).mp (by omega) with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hnPos : n ≠ 0 := by intro hz; subst n; omega
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnPos
        exact Or.inl ⟨n, by simpa only [arrivalTail_apply] using hn⟩
      · exact Or.inr ⟨n, hn⟩
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
      · have hLater := ha (show 0 < n + 1 by omega)
        simp only [arrivalTail_apply] at hn
        omega
      · have hLater := hb.monotone (Nat.zero_le n)
        omega

theorem partition_swap (a b : ℕ → ℤ) (base : ℤ) (h : RankPartition a b base) :
    RankPartition b a base := by
  refine ⟨fun i j => (h.1 j i).symm, ?_⟩
  intro r
  exact (h.2 r).trans or_comm

theorem merge_partition (a b : ℕ → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (base : ℤ) (h : RankPartition a b base) (n : ℕ) :
    mergeArrivals a b n = base + (n : ℤ) := by
  induction n generalizing a b base with
  | zero => simpa only [mergeArrivals_zero, Nat.cast_zero, add_zero] using partition_min a b ha hb base h
  | succ n ih =>
      rw [mergeArrivals_step a b ha.monotone hb.monotone n]
      split_ifs with hHead
      · have hTail : StrictMono (arrivalTail a) := by
          intro i j hij
          simpa only [arrivalTail_apply] using ha (Nat.add_lt_add_right hij 1)
        rw [ih (arrivalTail a) b hTail hb (base + 1) (partition_tail_left a b ha hb base h hHead)]
        omega
      · have hTail : StrictMono (arrivalTail b) := by
          intro i j hij
          simpa only [arrivalTail_apply] using hb (Nat.add_lt_add_right hij 1)
        have hPart := partition_tail_left b a hb ha base (partition_swap a b base h) (le_of_not_ge hHead)
        rw [ih a (arrivalTail b) ha hTail (base + 1) (partition_swap _ _ _ hPart)]
        omega

theorem merge_map (f : ℤ → ℝ) (hf : Monotone f) (a b : ℕ → ℤ) (n : ℕ) :
    mergeArrivals (fun i => f (a i)) (fun i => f (b i)) n = f (mergeArrivals a b n) := by
  induction n generalizing a b with
  | zero => simpa only [mergeArrivals_zero] using hf.map_min.symm
  | succ n ih =>
      have hA : arrivalTail (fun i => f (a i)) = fun i => f (arrivalTail a i) := by
        funext i; simp only [arrivalTail_apply]
      have hB : arrivalTail (fun i => f (b i)) = fun i => f (arrivalTail b i) := by
        funext i; simp only [arrivalTail_apply]
      rw [mergeArrivals_succ, hA, hB, ih, ih, mergeArrivals_succ]
      exact hf.map_max.symm

namespace Bilateral
open TwoSidedMerge

theorem ofLabel_strictMono (left right : Stream) (port : Bool) :
    StrictMono (fun i : ℤ => ofLabel left right (port, i)) := by
  intro i j hij
  have hTime : eventTime left right (port, i) ≤ eventTime left right (port, j) := by
    cases port
    · exact left.ordered hij.le
    · exact right.ordered hij.le
  change (toLex (eventTime left right (port, i), toLex (port, i)) : ℝ ×ₗ (Bool ×ₗ ℤ)) <
    toLex (eventTime left right (port, j), toLex (port, j))
  apply Prod.Lex.lt_iff.mpr
  rcases lt_or_eq_of_le hTime with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hij⟩)⟩

theorem rank_strictMono (left right : Stream) (port : Bool) :
    StrictMono (fun i : ℤ => rank left right (port, i)) := by
  intro i j hij
  change rank left right (port, i) < rank left right (port, j)
  rw [rank_eq, rank_eq]
  have h := (enumeration left right).symm.strictMono (ofLabel_strictMono left right port hij)
  change (enumeration left right).symm (ofLabel left right (port, i)) <
    (enumeration left right).symm (ofLabel left right (port, j)) at h
  omega

theorem rank_injective (left right : Stream) : Function.Injective (rank left right) := by
  intro a b hab
  have ha : pointedLabels left right (rank left right a) = a :=
    (pointedLabels_eq_iff left right _ a).mpr rfl
  have hb : pointedLabels left right (rank left right a) = b :=
    (pointedLabels_eq_iff left right _ b).mpr hab.symm
  exact ha.symm.trans hb

theorem merge_time_rank (left right : Stream) (label : Bool × ℤ) :
    (pointedMerge left right).time (rank left right label) = eventTime left right label := by
  have hLabel : pointedLabels left right (rank left right label) = label :=
    (pointedLabels_eq_iff left right _ label).mpr rfl
  have h := (pointedEnumeration left right (rank left right label)).property
  change (pointedMerge left right).time (rank left right label) =
    eventTime left right (pointedLabels left right (rank left right label)) at h
  rw [hLabel] at h
  exact h

noncomputable def inputRank (left right : Stream) (port : Bool) (t : ℝ) (n : ℕ) : ℤ :=
  rank left right (port, (if port then timeCut right.time t else timeCut left.time t) + (n : ℤ))

theorem inputRank_strictMono (left right : Stream) (port : Bool) (t : ℝ) :
    StrictMono (inputRank left right port t) := by
  intro i j hij
  apply rank_strictMono left right port
  have hCast : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr hij
  omega

theorem inputRank_partition (left right : Stream) (t : ℝ) :
    RankPartition (inputRank left right false t) (inputRank left right true t)
      (timeCut (pointedMerge left right).time t) := by
  constructor
  · intro i j h
    have hLabels := rank_injective left right h
    have hPorts := congrArg Prod.fst hLabels
    exact Bool.noConfusion hPorts
  · intro r
    constructor
    · intro hr
      have hFuture := (timeCut_spec (pointedMerge left right) t r).mpr hr
      rcases hLabel : pointedLabels left right r with ⟨port, i⟩
      have hRank : rank left right (port, i) = r := by
        simpa only [hLabel] using rank_pointedLabels left right r
      have hTime : (pointedMerge left right).time r = eventTime left right (port, i) := by
        rw [← hRank, merge_time_rank]
      rw [hTime] at hFuture
      cases port with
      | false =>
          have hCut := (timeCut_spec left t i).mp hFuture
          let n := (i - timeCut left.time t).toNat
          have hIndex : timeCut left.time t + (n : ℤ) = i := by dsimp [n]; omega
          apply Or.inl
          exact ⟨n, by simpa only [inputRank, Bool.false_eq_true, ↓reduceIte, hIndex] using hRank⟩
      | true =>
          have hCut := (timeCut_spec right t i).mp hFuture
          let n := (i - timeCut right.time t).toNat
          have hIndex : timeCut right.time t + (n : ℤ) = i := by dsimp [n]; omega
          apply Or.inr
          exact ⟨n, by simpa only [inputRank, ↓reduceIte, hIndex] using hRank⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · apply (timeCut_spec (pointedMerge left right) t _).mp
        rw [inputRank, merge_time_rank]
        apply (timeCut_spec left t _).mpr
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · apply (timeCut_spec (pointedMerge left right) t _).mp
        rw [inputRank, merge_time_rank]
        apply (timeCut_spec right t _).mpr
        simp only [↓reduceIte]
        omega

/-- The positive-time chronological merge in the finite model is exactly
the restriction of the concrete bilateral merge, including multiplicities. -/
theorem merge_restriction (left right : Stream) (t : ℝ) (n : ℕ) :
    mergeArrivals
      (fun i : ℕ => left.time (timeCut left.time t + (i : ℤ)))
      (fun i : ℕ => right.time (timeCut right.time t + (i : ℤ))) n =
      (pointedMerge left right).time
        (timeCut (pointedMerge left right).time t + (n : ℤ)) := by
  let merged := pointedMerge left right
  have hLeft : (fun i : ℕ => left.time (timeCut left.time t + (i : ℤ))) =
      fun i => merged.time (inputRank left right false t i) := by
    funext i
    exact (merge_time_rank left right (false, timeCut left.time t + (i : ℤ))).symm
  have hRight : (fun i : ℕ => right.time (timeCut right.time t + (i : ℤ))) =
      fun i => merged.time (inputRank left right true t i) := by
    funext i
    exact (merge_time_rank left right (true, timeCut right.time t + (i : ℤ))).symm
  rw [hLeft, hRight, merge_map merged.time merged.ordered,
    merge_partition _ _ (inputRank_strictMono left right false t)
      (inputRank_strictMono left right true t) _ (inputRank_partition left right t)]

end Bilateral
end ButterflyQueues.TailCoupling
