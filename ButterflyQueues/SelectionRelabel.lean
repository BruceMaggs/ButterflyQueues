module
public import ButterflyQueues.BilateralSelection
public import ButterflyQueues.MeasurableMerge
public import ButterflyQueues.StationaryRouting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter

namespace ButterflyQueues.BilateralSelection

noncomputable def selectedRank (marks : ℤ → Bool) (port : Bool) (i : ℤ) : ℤ :=
  if 0 ≤ i then (Nat.count (fun n => marks (n : ℤ) = port) i.toNat : ℤ)
  else -1 - (Nat.count (fun n => marks (-1 - (n : ℤ)) = port) (-1 - i).toNat : ℤ)

@[simp] theorem selectedRank_nat (marks : ℤ → Bool) (port : Bool) (n : ℕ) :
    selectedRank marks port (n : ℤ) = Nat.count (fun k => marks (k : ℤ) = port) n := by
  simp [selectedRank]

@[simp] theorem selectedRank_negSucc (marks : ℤ → Bool) (port : Bool) (n : ℕ) :
    selectedRank marks port (-1 - (n : ℤ)) =
      -1 - (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℤ) := by
  have hNeg : ¬0 ≤ -1 - (n : ℤ) := by omega
  unfold selectedRank
  rw [ite_eq_right hNeg]
  have hCast : (-1 - (-1 - (n : ℤ))).toNat = n := by omega
  rw [hCast]

theorem selectedRank_index (marks : ℤ → Bool) (port : Bool)
    (hRec : Recurs marks port) (i : ℤ) : selectedRank marks port (index marks port i) = i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [index_nat, selectedRank_nat, Nat.count_nth_of_infinite hRec.1]
  · have hI : i = -1 - (((-1 - i).toNat : ℕ) : ℤ) := by omega
    rw [hI, index_negSucc, selectedRank_negSucc, Nat.count_nth_of_infinite hRec.2]

theorem index_selectedRank (marks : ℤ → Bool) (port : Bool) (i : ℤ)
    (hMark : marks i = port) : index marks port (selectedRank marks port i) = i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [selectedRank_nat, index_nat, Nat.nth_count hMark]
  · let n := (-1 - i).toNat
    have hI : i = -1 - (n : ℤ) := by dsimp [n]; omega
    rw [hI, selectedRank_negSucc, index_negSucc, Nat.nth_count (hI ▸ hMark)]

noncomputable def relabelOffset (marks : ℤ → Bool) (port : Bool) (k : ℤ) : ℤ :=
  selectedRank marks port (index (StationaryRouting.shift marks k) port 0 + k)

/-- Changing the local arrival label origin induces one integer translation
of the selected port's departure labels. -/
theorem index_shift (marks : ℤ → Bool) (port : Bool) (k : ℤ)
    (hOld : Recurs marks port) (hNew : Recurs (StationaryRouting.shift marks k) port) (i : ℤ) :
    index (StationaryRouting.shift marks k) port i + k =
      index marks port (i + relabelOffset marks port k) := by
  let f : ℤ → ℤ := fun j => selectedRank marks port
    (index (StationaryRouting.shift marks k) port j + k)
  have hMap (j : ℤ) : index marks port (f j) =
      index (StationaryRouting.shift marks k) port j + k := by
    apply index_selectedRank
    exact index_mem (StationaryRouting.shift marks k) port hNew j
  have hStrict : StrictMono f := by
    intro a b hab
    apply (index_strictMono marks port hOld).lt_iff_lt.mp
    rw [hMap, hMap]
    have h := (index_strictMono _ port hNew) hab
    omega
  have hOnto : Function.Surjective f := by
    intro j
    have hMark : (StationaryRouting.shift marks k) (index marks port j - k) = port := by
      change marks (index marks port j - k + k) = port
      rw [sub_add_cancel]
      exact index_mem marks port hOld j
    refine ⟨selectedRank (StationaryRouting.shift marks k) port (index marks port j - k), ?_⟩
    apply (index_strictMono marks port hOld).injective
    rw [hMap, index_selectedRank _ _ _ hMark, sub_add_cancel]
  let e : ℤ ≃o ℤ := hStrict.orderIsoOfSurjective f hOnto
  have hE := TwoSidedMerge.int_orderIso_apply e i
  change f i = i + relabelOffset marks port k at hE
  rw [← hE, hMap]

theorem recurs_shift (marks : ℤ → Bool) (port : Bool) (k : ℤ) (hRec : Recurs marks port) :
    Recurs (StationaryRouting.shift marks k) port := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j, hj, hBound⟩ := hRec.1.exists_gt (k + (N : ℤ)).toNat
    let n := ((j : ℤ) - k).toNat
    have hCast : (n : ℤ) = (j : ℤ) - k := by dsimp [n]; omega
    refine ⟨n, ?_, ?_⟩
    · change marks ((n : ℤ) + k) = port
      rw [hCast, sub_add_cancel]
      exact hj
    · omega
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨j, hj, hBound⟩ := hRec.2.exists_gt ((N : ℤ) - k).toNat
    let n := ((j : ℤ) + k).toNat
    have hCast : (n : ℤ) = (j : ℤ) + k := by dsimp [n]; omega
    refine ⟨n, ?_, ?_⟩
    · change marks (-1 - (n : ℤ) + k) = port
      rw [hCast, show -1 - ((j : ℤ) + k) + k = -1 - (j : ℤ) by omega]
      exact hj
    · omega

theorem relabelOffset_zero (marks : ℤ → Bool) (port : Bool) (hRec : Recurs marks port) :
    relabelOffset marks port 0 = 0 := by
  have hShift : StationaryRouting.shift marks 0 = marks := by
    funext i
    simp [StationaryRouting.shift]
  unfold relabelOffset
  rw [hShift, add_zero, selectedRank_index marks port hRec]

theorem relabelOffset_add (marks : ℤ → Bool) (port : Bool) (k l : ℤ)
    (hRec : Recurs marks port) :
    relabelOffset marks port (k + l) =
      relabelOffset (StationaryRouting.shift marks k) port l + relabelOffset marks port k := by
  have hK := recurs_shift marks port k hRec
  have hL := recurs_shift (StationaryRouting.shift marks k) port l hK
  have hKL := recurs_shift marks port (k + l) hRec
  have hShift : StationaryRouting.shift (StationaryRouting.shift marks k) l =
      StationaryRouting.shift marks (k + l) := by
    funext i
    unfold StationaryRouting.shift
    congr 1
    omega
  have hTotal := index_shift marks port (k + l) hRec hKL 0
  have hInner := index_shift (StationaryRouting.shift marks k) port l hK hL 0
  have hOuter := index_shift marks port k hRec hK
    (relabelOffset (StationaryRouting.shift marks k) port l)
  rw [hShift] at hInner
  simp only [zero_add] at hTotal hInner
  apply (index_strictMono marks port hRec).injective
  rw [← hTotal, ← hOuter, ← hInner]
  omega

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_selectedRank (marks : Ω → ℤ → Bool)
    (hMarks : ∀ i, Measurable (fun ω => marks ω i)) (port : Bool) (i : ℤ) :
    Measurable (fun ω => selectedRank (marks ω) port i) := by
  unfold selectedRank
  split_ifs
  · exact (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
      (measurable_count _ (fun n => (measurableSet_singleton port).preimage (hMarks n)) _)
  · exact measurable_const.sub ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
      (measurable_count _ (fun n => (measurableSet_singleton port).preimage (hMarks (-1 - n))) _))

theorem measurable_integer_eval {E : Type*} [MeasurableSpace E]
    (f : Ω → ℤ → E) (hF : ∀ i, Measurable (fun ω => f ω i))
    (label : Ω → ℤ) (hLabel : Measurable label) : Measurable (fun ω => f ω (label ω)) := by
  have hEval : Measurable (fun pair : ℤ × Ω => f pair.2 pair.1) :=
    measurable_from_prod_countable_right hF
  have hPair : Measurable (fun ω => (label ω, ω)) := hLabel.prodMk measurable_id
  have h := hEval.comp hPair
  have hFunction : ((fun pair : ℤ × Ω => f pair.2 pair.1) ∘ (fun ω => (label ω, ω))) =
      (fun ω => f ω (label ω)) := by funext ω; rfl
  rw [hFunction] at h
  exact h

theorem measurable_relabelOffset (marks : Ω → ℤ → Bool)
    (hMarks : ∀ i, Measurable (fun ω => marks ω i)) (port : Bool)
    (k : Ω → ℤ) (hK : Measurable k) :
    Measurable (fun ω => relabelOffset (marks ω) port (k ω)) := by
  have hShift : ∀ i, Measurable (fun ω => (StationaryRouting.shift (marks ω) (k ω)) i) := by
    intro i
    exact measurable_integer_eval marks hMarks _ (measurable_const.add hK)
  have hIndex := measurable_index (fun ω => StationaryRouting.shift (marks ω) (k ω)) hShift port 0
  exact measurable_integer_eval (fun ω => selectedRank (marks ω) port)
    (measurable_selectedRank marks hMarks port) _ (hIndex.add hK)

theorem measurableSet_recurs (marks : Ω → ℤ → Bool)
    (hMarks : ∀ i, Measurable (fun ω => marks ω i)) (port : Bool) :
    MeasurableSet {ω | Recurs (marks ω) port} := by
  have hOne (labels : ℕ → ℤ) : MeasurableSet
      {ω | (Set.ofPred (fun n : ℕ => marks ω (labels n) = port)).Infinite} := by
    have hSet : {ω | (Set.ofPred (fun n : ℕ => marks ω (labels n) = port)).Infinite} =
        ⋂ N : ℕ, ⋃ n : ℕ, {ω | marks ω (labels n) = port ∧ N < n} := by
      ext ω
      simp [Set.infinite_iff_exists_gt]
    rw [hSet]
    apply MeasurableSet.iInter
    intro N
    apply MeasurableSet.iUnion
    intro n
    have hLt : MeasurableSet {ω : Ω | N < n} := by
      by_cases h : N < n <;> simp [h]
    exact ((measurableSet_singleton port).preimage (hMarks (labels n))).inter hLt
  exact (hOne (fun n => (n : ℤ))).inter (hOne (fun n => -1 - (n : ℤ)))

end ButterflyQueues.BilateralSelection
