module
public import ButterflyQueues.BilateralQueueRestriction
public import ButterflyQueues.TwoSidedMerge

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.TailCoupling

/-- Label of the first event strictly after t; defined also on irregular
paths, with the usual nth fallback. -/
noncomputable def timeCut (a : ℤ → ℝ) (t : ℝ) : ℤ :=
  if t < a 0 then -(Nat.nth (fun n : ℕ => a (-1 - (n : ℤ)) ≤ t) 0 : ℤ)
  else (Nat.nth (fun n : ℕ => t < a (n : ℤ)) 0 : ℤ)

theorem timeCut_spec (a : TwoSidedMerge.Stream) (t : ℝ) (i : ℤ) :
    t < a.time i ↔ timeCut a.time t ≤ i := by
  classical
  have hPast : ∃ n : ℕ, a.time (-1 - (n : ℤ)) ≤ t := by
    obtain ⟨j, hj⟩ := a.past t
    refine ⟨(-j).toNat, ?_⟩
    have hIndex : -1 - (((-j).toNat : ℕ) : ℤ) ≤ j := by
      have h := Int.self_le_toNat (-j)
      omega
    exact (a.ordered hIndex).trans (le_of_lt hj)
  have hFuture : ∃ n : ℕ, t < a.time (n : ℤ) := by
    obtain ⟨j, hj⟩ := a.future t
    exact ⟨j.toNat, hj.trans_le (a.ordered (Int.self_le_toNat j))⟩
  by_cases hZero : t < a.time 0
  · dsimp only [timeCut]
    rw [ite_eq_left hZero, Nat.nth_zero_of_exists hPast]
    constructor
    · intro hi
      by_contra hNot
      have hIndex : i ≤ -1 - (Nat.find hPast : ℤ) := by omega
      have hBound := (a.ordered hIndex).trans (Nat.find_spec hPast)
      linarith
    · intro hi
      by_cases hNonneg : 0 ≤ i
      · exact hZero.trans_le (a.ordered hNonneg)
      · let n := (-1 - i).toNat
        have hIndex : -1 - (n : ℤ) = i := by dsimp [n]; omega
        have hSmall : n < Nat.find hPast := by dsimp [n]; omega
        have hNot := Nat.find_min hPast hSmall
        rw [hIndex] at hNot
        exact lt_of_not_ge hNot
  · dsimp only [timeCut]
    rw [ite_eq_right hZero, Nat.nth_zero_of_exists hFuture]
    constructor
    · intro hi
      by_contra hNot
      by_cases hNeg : i < 0
      · have hBound := a.ordered (le_of_lt hNeg)
        linarith
      · have hIndex : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg (by omega)
        have hSmall : i.toNat < Nat.find hFuture := by omega
        have hBound := Nat.find_min hFuture hSmall
        rw [hIndex] at hBound
        exact hBound hi
    · intro hi
      exact (Nat.find_spec hFuture).trans_le (a.ordered hi)

theorem measurable_timeCut {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → ℤ → ℝ) (ha : ∀ i, Measurable (fun ω => a ω i)) (t : ℝ) :
    Measurable (fun ω => timeCut (a ω) t) := by
  have hBack := BilateralSelection.measurable_nth
    (fun ω (n : ℕ) => a ω (-1 - (n : ℤ)) ≤ t)
    (fun n => measurableSet_le (ha _) measurable_const) 0
  have hForward := BilateralSelection.measurable_nth
    (fun ω (n : ℕ) => t < a ω (n : ℤ))
    (fun n => measurableSet_lt measurable_const (ha _)) 0
  exact Measurable.ite (measurableSet_lt measurable_const (ha 0))
    (((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hBack).neg)
    ((measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hForward)

/-- A regular all-time queue yields a concrete finite initial queue at time
zero. No initial queue length or clearance bound is supplied as a premise. -/
noncomputable def initialAtZero (a d : TwoSidedMerge.Stream)
    (hRelease : ∀ i, a.time i + 1 ≤ d.time i) : InitialQueue := by
  let cut := timeCut a.time 0
  let first := timeCut d.time 0
  have hOrder : first ≤ cut := by
    apply (timeCut_spec d 0 cut).mp
    have hArrival := (timeCut_spec a 0 cut).mpr le_rfl
    linarith [hRelease cut]
  exact bilateralInitial d.time d.ordered first cut hOrder

theorem output_initialAtZero (a d : TwoSidedMerge.Stream)
    (hRelease : ∀ i, a.time i + 1 ≤ d.time i)
    (hRec : ∀ i, d.time (i + 1) = max (a.time (i + 1)) (d.time i) + 1) (n : ℕ) :
    output (initialAtZero a d hRelease)
      (fun k : ℕ => a.time (timeCut a.time 0 + (k : ℤ))) n =
        d.time (timeCut d.time 0 + (n : ℤ)) := by
  have hOrder : timeCut d.time 0 ≤ timeCut a.time 0 := by
    apply (timeCut_spec d 0 _).mp
    have hArrival := (timeCut_spec a 0 (timeCut a.time 0)).mpr le_rfl
    linarith [hRelease (timeCut a.time 0)]
  exact bilateral_output_restriction a.time d.time d.ordered hRec
    (timeCut d.time 0) (timeCut a.time 0) hOrder
    (fun k => le_of_lt ((timeCut_spec a 0 _).mpr (by omega))) n

end ButterflyQueues.TailCoupling
