module
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Set Filter
open scoped BigOperators Topology
noncomputable section
namespace ButterflyQueues.PSVirtualClock

/-- Physical time accrued by the root and all previously born unit jobs
when the shared virtual service clock reaches t. -/
def cumulative {m : ℕ} (births : Fin m → ℝ) (t : ℝ) : ℝ :=
  min 1 t + ∑ j : Fin m, min 1 (t - births j)

def physical {m : ℕ} (births : Fin m → ℝ) (i : Fin m) : ℝ :=
  min 1 (births i) + ∑ j : Fin m with j < i, min 1 (births i - births j)

def lastOrZero : {m : ℕ} → (Fin m → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, x => x (Fin.last m)

def VirtualGood : {m : ℕ} → (Fin m → ℝ) → Prop
  | 0, _ => True
  | m + 1, x => VirtualGood (fun i : Fin m => x i.castSucc) ∧
      lastOrZero (fun i : Fin m => x i.castSucc) < x (Fin.last m) ∧
      x (Fin.last m) < lastOrZero (fun i : Fin m => x i.castSucc) + 1

def PhysicalGood : {m : ℕ} → (Fin m → ℝ) → Prop
  | 0, _ => True
  | m + 1, x => PhysicalGood (fun i : Fin m => x i.castSucc) ∧
      lastOrZero (fun i : Fin m => x i.castSucc) < x (Fin.last m) ∧
      x (Fin.last m) < (m + 1 : ℝ)

theorem continuous_cumulative {m : ℕ} (births : Fin m → ℝ) : Continuous (cumulative births) := by
  unfold cumulative
  fun_prop

theorem continuous_physical (m : ℕ) : Continuous (physical : (Fin m → ℝ) → (Fin m → ℝ)) := by
  apply continuous_pi
  intro i
  unfold physical
  fun_prop

theorem physical_castSucc {m : ℕ} (births : Fin (m + 1) → ℝ) (i : Fin m) :
    physical births i.castSucc = physical (fun j : Fin m => births j.castSucc) i := by
  classical
  simp only [physical, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  have hLast : ¬ Fin.last m < i.castSucc := not_lt.mpr (Fin.le_last _)
  simp only [hLast, ↓reduceIte, add_zero, Fin.castSucc_lt_castSucc_iff]

theorem physical_last {m : ℕ} (births : Fin (m + 1) → ℝ) :
    physical births (Fin.last m) = cumulative (fun j : Fin m => births j.castSucc) (births (Fin.last m)) := by
  classical
  simp only [physical, Finset.sum_filter, cumulative]
  rw [Fin.sum_univ_castSucc]
  simp

theorem cumulative_at_last {m : ℕ} (births : Fin m → ℝ) :
    cumulative births (lastOrZero births) = lastOrZero (physical births) := by
  cases m with
  | zero => simp [cumulative, lastOrZero]
  | succ m =>
      rw [lastOrZero, lastOrZero, physical_last]
      unfold cumulative
      rw [Fin.sum_univ_castSucc]
      simp

theorem virtualGood_nonnegative {m : ℕ} {births : Fin m → ℝ} (hg : VirtualGood births) :
    0 ≤ lastOrZero births := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hp := ih hg.1
      exact hp.trans hg.2.1.le

theorem virtualGood_max {m : ℕ} {births : Fin m → ℝ} (hg : VirtualGood births) :
    ∀ i, births i ≤ lastOrZero births := by
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact le_rfl
      · exact (ih hg.1 j).trans hg.2.1.le

theorem cumulative_full {m : ℕ} {births : Fin m → ℝ} (hg : VirtualGood births) :
    cumulative births (lastOrZero births + 1) = (m + 1 : ℝ) := by
  have hp := virtualGood_nonnegative hg
  have hEach (i : Fin m) : min 1 (lastOrZero births + 1 - births i) = 1 :=
    min_eq_left (by have hi := virtualGood_max hg i; linarith)
  simp only [cumulative, min_eq_left (by linarith : (1 : ℝ) ≤ lastOrZero births + 1), hEach]
  simp [add_comm]

theorem cumulative_strict {m : ℕ} {births : Fin m → ℝ} (hg : VirtualGood births) :
    StrictMonoOn (cumulative births) (Icc (lastOrZero births) (lastOrZero births + 1)) := by
  intro s hs t ht hst
  cases m with
  | zero =>
      have hsBound : s ≤ 1 := by simpa [lastOrZero] using hs.2
      have htBound : t ≤ 1 := by simpa [lastOrZero] using ht.2
      simp only [cumulative, Fin.sum_univ_zero, add_zero]
      rw [min_eq_right hsBound, min_eq_right htBound]
      exact hst
  | succ m =>
      apply add_lt_add_of_le_of_lt (min_le_min_left 1 hst.le)
      apply Finset.sum_lt_sum
      · intro i _
        exact min_le_min_left 1 (sub_le_sub_right hst.le _)
      · refine ⟨Fin.last m, Finset.mem_univ _, ?_⟩
        have hS : s - births (Fin.last m) ≤ 1 := by have hsBound : s ≤ births (Fin.last m) + 1 := hs.2; linarith
        have hT : t - births (Fin.last m) ≤ 1 := by have htBound : t ≤ births (Fin.last m) + 1 := ht.2; linarith
        rw [min_eq_right hS, min_eq_right hT]
        linarith

/-- Every admissible physical next-arrival epoch has one and only one
virtual next-arrival epoch, within one unit of the preceding virtual birth. -/
theorem next_virtual_exists {m : ℕ} {births : Fin m → ℝ} (hg : VirtualGood births)
    (arrival : ℝ) (hLower : lastOrZero (physical births) < arrival) (hUpper : arrival < (m + 1 : ℝ)) :
    ∃ t ∈ Ioo (lastOrZero births) (lastOrZero births + 1), cumulative births t = arrival := by
  have hRange : arrival ∈ Icc (cumulative births (lastOrZero births))
      (cumulative births (lastOrZero births + 1)) := by
    rw [cumulative_at_last, cumulative_full hg]
    exact ⟨hLower.le, hUpper.le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show lastOrZero births ≤ lastOrZero births + 1 by linarith)
    (continuous_cumulative births).continuousOn hRange
  refine ⟨t, ⟨?_, ?_⟩, he⟩
  · by_contra hNot
    have htEq : t = lastOrZero births := le_antisymm (le_of_not_gt hNot) ht.1
    rw [htEq, cumulative_at_last] at he
    linarith
  · by_contra hNot
    have htEq : t = lastOrZero births + 1 := le_antisymm ht.2 (le_of_not_gt hNot)
    rw [htEq, cumulative_full hg] at he
    linarith

theorem physical_good {m : ℕ} {births : Fin m → ℝ} (hg : VirtualGood births) : PhysicalGood (physical births) := by
  induction m with
  | zero => trivial
  | succ m ih =>
      change PhysicalGood (fun i : Fin m => physical births i.castSucc) ∧
        lastOrZero (fun i : Fin m => physical births i.castSucc) < physical births (Fin.last m) ∧
        physical births (Fin.last m) < (m + 1 : ℝ)
      simp_rw [physical_castSucc]
      rw [physical_last]
      let previous : Fin m → ℝ := fun i => births i.castSucc
      have hPrevious : VirtualGood previous := hg.1
      have hLow : lastOrZero previous < births (Fin.last m) := hg.2.1
      have hHigh : births (Fin.last m) < lastOrZero previous + 1 := hg.2.2
      have hStrict := cumulative_strict hPrevious
      refine ⟨ih hg.1, ?_, ?_⟩
      · have h := hStrict ⟨le_rfl, by linarith⟩ ⟨hLow.le, hHigh.le⟩ hLow
        rw [cumulative_at_last] at h
        exact h
      · have h := hStrict ⟨hLow.le, hHigh.le⟩ ⟨by linarith, le_rfl⟩ hHigh
        rw [cumulative_full hPrevious] at h
        exact h

theorem physical_surjective {m : ℕ} (arrivals : Fin m → ℝ) (hg : PhysicalGood arrivals) :
    ∃ births : Fin m → ℝ, VirtualGood births ∧ physical births = arrivals := by
  induction m with
  | zero => exact ⟨arrivals, trivial, Subsingleton.elim _ _⟩
  | succ m ih =>
      obtain ⟨before, hBefore, hMap⟩ := ih (fun i : Fin m => arrivals i.castSucc) hg.1
      have hLower : lastOrZero (physical before) < arrivals (Fin.last m) := by
        rw [hMap]
        exact hg.2.1
      obtain ⟨t, ht, he⟩ := next_virtual_exists hBefore (arrivals (Fin.last m)) hLower hg.2.2
      refine ⟨Fin.snoc before t, ?_, ?_⟩
      · simpa only [VirtualGood, Fin.snoc_castSucc, Fin.snoc_last] using ⟨hBefore, ht.1, ht.2⟩
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [physical_last]
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using he
        · rw [physical_castSucc]
          simpa only [Fin.snoc_castSucc] using congrFun hMap j

theorem physical_injective {m : ℕ} {first second : Fin m → ℝ}
    (hFirst : VirtualGood first) (hSecond : VirtualGood second) (hEq : physical first = physical second) : first = second := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
      have hOld : physical (fun i : Fin m => first i.castSucc) = physical (fun i : Fin m => second i.castSucc) := by
        funext i
        have he := congrFun hEq i.castSucc
        simpa only [physical_castSucc] using he
      have hPrefix := ih hFirst.1 hSecond.1 hOld
      have hAtLast := congrFun hEq (Fin.last m)
      rw [physical_last, physical_last, ← hPrefix] at hAtLast
      have hLast : first (Fin.last m) = second (Fin.last m) :=
        (cumulative_strict hFirst.1).injOn ⟨hFirst.2.1.le, hFirst.2.2.le⟩
          (by rw [hPrefix]; exact ⟨hSecond.2.1.le, hSecond.2.2.le⟩) hAtLast
      funext i
      exact Fin.lastCases hLast (fun j => congrFun hPrefix j) i

/-- The physical/virtual arrival map is a genuine bijection between
unit-job busy-period domains; no missing inverse-map hypothesis is used. -/
theorem physical_image (m : ℕ) :
    physical '' {births : Fin m → ℝ | VirtualGood births} = {arrivals | PhysicalGood arrivals} := by
  ext arrivals
  constructor
  · rintro ⟨births, hg, rfl⟩
    exact physical_good hg
  · intro hg
    obtain ⟨births, hb, he⟩ := physical_surjective arrivals hg
    exact ⟨births, hb, he⟩
end ButterflyQueues.PSVirtualClock