module
public import ButterflyQueues.FiniteCountingWindows
public import ButterflyQueues.BilateralSelection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace ButterflyQueues.NatRoutingPoints
open FiniteCountingWindows

def select (arrival : ℕ → ℝ) (marks : ℕ → Bool) (port : Bool) : ℕ → ℝ :=
  fun n => arrival (Nat.nth (fun j => marks j = port) n)

/-- This is a partition of local arrival ranks. Routing choices are
not attached to packet identities shared across service disciplines. -/
def rankEquiv (marks : ℕ → Bool) (hInfinite : ∀ port, {n | marks n = port}.Infinite) : Bool × ℕ ≃ ℕ where
  toFun pair := Nat.nth (fun j => marks j = pair.1) pair.2
  invFun n := (marks n, Nat.count (fun j => marks j = marks n) n)
  left_inv pair := by
    obtain ⟨port, n⟩ := pair
    have hm := Nat.nth_mem_of_infinite (hInfinite port) n
    apply Prod.ext
    · exact hm
    · change Nat.count (fun j => marks j = marks (Nat.nth (fun j => marks j = port) n))
        (Nat.nth (fun j => marks j = port) n) = n
      rw [hm]
      exact Nat.count_nth (fun hf => False.elim ((hInfinite port) hf))
  right_inv n := Nat.nth_count rfl

/-- The two routed point measures sum to the entire actual arrival
measure. This preserves simultaneous arrivals with their multiplicities. -/
theorem points_eq (arrival : ℕ → ℝ) (marks : ℕ → Bool)
    (hInfinite : ∀ port, {n | marks n = port}.Infinite) :
    natMeasure (select arrival marks false) + natMeasure (select arrival marks true) = natMeasure arrival := by
  have h := Measure.sum_comp_equiv (rankEquiv marks hInfinite)
    (fun n : ℕ => Measure.dirac (arrival n))
  change (Measure.sum fun pair : Bool × ℕ => Measure.dirac
    (arrival (Nat.nth (fun j => marks j = pair.1) pair.2))) =
      Measure.sum (fun n : ℕ => Measure.dirac (arrival n)) at h
  rw [← Measure.sum_sum (fun port : Bool => fun n : ℕ =>
    Measure.dirac (arrival (Nat.nth (fun j => marks j = port) n)))] at h
  rw [Measure.sum_bool] at h
  simpa only [natMeasure, select, rankEquiv, Function.comp_apply, add_comm] using h

theorem counts_eq (arrival : ℕ → ℝ) (marks : ℕ → Bool)
    (hInfinite : ∀ port, {n | marks n = port}.Infinite) (region : Set ℝ) :
    natMeasure (select arrival marks false) region + natMeasure (select arrival marks true) region =
      natMeasure arrival region := by
  rw [← points_eq arrival marks hInfinite, add_apply]
end ButterflyQueues.NatRoutingPoints
