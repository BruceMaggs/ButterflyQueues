module
public import ButterflyQueues.RoutingRate
public import ButterflyQueues.TwoSidedMerge
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology

namespace ButterflyQueues.BilateralSelection

theorem nth_eq_iff (predicate : ℕ → Prop) [DecidablePred predicate] (n k : ℕ) :
    Nat.nth predicate n = k ↔ (predicate k ∧ Nat.count predicate k = n) ∨
      (k = 0 ∧ ¬∃ j, predicate j ∧ Nat.count predicate j = n) := by
  have hMissing (h : ¬∃ j, predicate j ∧ Nat.count predicate j = n) :
      Nat.nth predicate n = 0 := by
    by_cases hf : (Set.ofPred predicate).Finite
    · by_cases hn : n < hf.toFinset.card
      · exact False.elim (h ⟨_, Nat.nth_mem_of_lt_card hf hn,
          Nat.count_nth_of_lt_card_finite hf hn⟩)
      · exact Nat.nth_of_card_le hf (by omega)
    · have hi : (Set.ofPred predicate).Infinite := hf
      exact False.elim (h ⟨_, Nat.nth_mem_of_infinite hi n,
        Nat.count_nth_of_infinite hi n⟩)
  constructor
  · intro h
    by_cases he : ∃ j, predicate j ∧ Nat.count predicate j = n
    · obtain ⟨j, hj, hCount⟩ := he
      have hNth := Nat.nth_count hj
      rw [hCount, h] at hNth
      subst j
      exact Or.inl ⟨hj, hCount⟩
    · exact Or.inr ⟨h.symm.trans (hMissing he), he⟩
  · rintro (⟨hPred, hCount⟩ | ⟨rfl, hNone⟩)
    · simpa only [hCount] using Nat.nth_count hPred
    · exact hMissing hNone

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_count (predicate : Ω → ℕ → Prop) [∀ ω, DecidablePred (predicate ω)]
    (hPred : ∀ n, MeasurableSet {ω | predicate ω n}) (n : ℕ) :
    Measurable (fun ω => Nat.count (predicate ω) n) := by
  induction n with
  | zero => simpa only [Nat.count_zero] using (measurable_const : Measurable (fun _ : Ω => (0 : ℕ)))
  | succ n ih =>
    simp only [Nat.count_succ]
    exact ih.add (Measurable.ite (hPred n) measurable_const measurable_const)

theorem measurable_nth (predicate : Ω → ℕ → Prop)
    (hPred : ∀ n, MeasurableSet {ω | predicate ω n}) (n : ℕ) :
    Measurable (fun ω => Nat.nth (predicate ω) n) := by
  classical
  apply measurable_to_countable'
  intro k
  have hGood (j : ℕ) : MeasurableSet {ω | predicate ω j ∧ Nat.count (predicate ω) j = n} :=
    (hPred j).inter ((measurableSet_singleton n).preimage (measurable_count predicate hPred j))
  have hExists : MeasurableSet {ω | ∃ j, predicate ω j ∧ Nat.count (predicate ω) j = n} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hGood
  have hSet : {ω | Nat.nth (predicate ω) n = k} =
      {ω | predicate ω k ∧ Nat.count (predicate ω) k = n} ∪
        ({ω : Ω | k = 0} ∩ {ω | ∃ j, predicate ω j ∧ Nat.count (predicate ω) j = n}ᶜ) := by
    ext ω
    exact nth_eq_iff _ _ _
  change MeasurableSet {ω | Nat.nth (predicate ω) n = k}
  rw [hSet]
  have hZero : MeasurableSet {ω : Ω | k = 0} := by
    by_cases h : k = 0 <;> simp [h]
  exact (hGood k).union (hZero.inter hExists.compl)

noncomputable def index (marks : ℤ → Bool) (port : Bool) (i : ℤ) : ℤ :=
  if 0 ≤ i then (Nat.nth (fun n => marks (n : ℤ) = port) i.toNat : ℤ)
  else -1 - (Nat.nth (fun n => marks (-1 - (n : ℤ)) = port) (-1 - i).toNat : ℤ)

@[simp] theorem index_nat (marks : ℤ → Bool) (port : Bool) (n : ℕ) :
    index marks port (n : ℤ) = Nat.nth (fun k => marks (k : ℤ) = port) n := by
  simp [index]

@[simp] theorem index_negSucc (marks : ℤ → Bool) (port : Bool) (n : ℕ) :
    index marks port (-1 - (n : ℤ)) =
      -1 - (Nat.nth (fun k => marks (-1 - (k : ℤ)) = port) n : ℤ) := by
  have hNeg : ¬0 ≤ -1 - (n : ℤ) := by omega
  unfold index
  rw [ite_eq_right hNeg]
  have hCast : (-1 - (-1 - (n : ℤ))).toNat = n := by omega
  rw [hCast]

theorem measurable_index (marks : Ω → ℤ → Bool)
    (hMarks : ∀ i, Measurable (fun ω => marks ω i)) (port : Bool) (i : ℤ) :
    Measurable (fun ω => index (marks ω) port i) := by
  unfold index
  split_ifs
  · exact (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
      (measurable_nth _ (fun n => (measurableSet_singleton port).preimage (hMarks n)) _)
  · exact measurable_const.sub ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp
      (measurable_nth _ (fun n => (measurableSet_singleton port).preimage (hMarks (-1 - n))) _))

def Recurs (marks : ℤ → Bool) (port : Bool) : Prop :=
  (Set.ofPred (fun n : ℕ => marks (n : ℤ) = port)).Infinite ∧
    (Set.ofPred (fun n : ℕ => marks (-1 - (n : ℤ)) = port)).Infinite

theorem index_mem (marks : ℤ → Bool) (port : Bool) (hRec : Recurs marks port) (i : ℤ) :
    marks (index marks port i) = port := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [index_nat]
    exact Nat.nth_mem_of_infinite hRec.1 n
  · have hI : i = -1 - (((-1 - i).toNat : ℕ) : ℤ) := by omega
    rw [hI, index_negSucc]
    exact Nat.nth_mem_of_infinite hRec.2 _

theorem index_strictMono (marks : ℤ → Bool) (port : Bool) (hRec : Recurs marks port) :
    StrictMono (index marks port) := by
  apply strictMono_int_of_lt_succ
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, index_nat, index_nat]
    exact_mod_cast Nat.nth_strictMono hRec.1 (Nat.lt_succ_self n)
  · by_cases hBoundary : i = -1
    · subst i
      change index marks port (-1 - ((0 : ℕ) : ℤ)) < index marks port ((0 : ℕ) : ℤ)
      rw [index_negSucc, index_nat]
      omega
    · let n := (-2 - i).toNat
      have hI : i = -1 - ((n + 1 : ℕ) : ℤ) := by dsimp [n]; omega
      have hNext : i + 1 = -1 - (n : ℤ) := by omega
      rw [hNext, hI, index_negSucc, index_negSucc]
      have h := Nat.nth_strictMono hRec.2 (Nat.lt_succ_self n)
      simp only [Nat.succ_eq_add_one] at h
      omega

theorem index_surjective (marks : ℤ → Bool) (port : Bool) (i : ℤ) (hMark : marks i = port) :
    ∃ j, index marks port j = i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    refine ⟨(Nat.count (fun k => marks (k : ℤ) = port) n : ℤ), ?_⟩
    rw [index_nat, Nat.nth_count hMark]
  · let n := (-1 - i).toNat
    have hI : -1 - (n : ℤ) = i := by dsimp [n]; omega
    refine ⟨-1 - (Nat.count (fun k => marks (-1 - (k : ℤ)) = port) n : ℤ), ?_⟩
    rw [index_negSucc, Nat.nth_count (hI.symm ▸ hMark), hI]

theorem sum_selected (marks : ℤ → Bool) (port : Bool) (hRec : Recurs marks port)
    {E : Type*} [MeasurableSpace E] (events : ℤ → MeasureTheory.Measure E) :
    MeasureTheory.Measure.sum (fun j => events (index marks port j)) =
      MeasureTheory.Measure.sum (fun i => if marks i = port then events i else 0) := by
  have hInjective := (index_strictMono marks port hRec).injective
  have hFunction : Function.extend (index marks port)
      (fun j => events (index marks port j)) 0 =
      (fun i => if marks i = port then events i else 0) := by
    funext i
    by_cases hMark : marks i = port
    · obtain ⟨j, rfl⟩ := index_surjective marks port i hMark
      rw [hInjective.extend_apply]
      simp [index_mem marks port hRec]
    · rw [Function.extend_apply' _ _ i (by
        rintro ⟨j, rfl⟩
        exact hMark (index_mem marks port hRec j))]
      simp [hMark]
  rw [← hFunction]
  exact (MeasureTheory.Measure.sum_extend_zero hInjective _).symm

end ButterflyQueues.BilateralSelection
