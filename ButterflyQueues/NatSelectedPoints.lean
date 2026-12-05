module
public import ButterflyQueues.NatRoutingPoints
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace ButterflyQueues.NatSelectedPoints

/-- Selecting one infinite routing color retains exactly its events,
with multiplicities, as a complete point measure. -/
theorem sum_selected (marks : ℕ → Bool) (port : Bool)
    (hInfinite : {n | marks n = port}.Infinite)
    {E : Type*} [MeasurableSpace E] (events : ℕ → Measure E) :
    Measure.sum (fun j => events (Nat.nth (fun k => marks k = port) j)) =
      Measure.sum (fun i => if marks i = port then events i else 0) := by
  have hInjective := (Nat.nth_strictMono hInfinite).injective
  have hFunction : Function.extend (Nat.nth (fun k => marks k = port))
      (fun j => events (Nat.nth (fun k => marks k = port) j)) 0 =
      (fun i => if marks i = port then events i else 0) := by
    funext i
    by_cases hMark : marks i = port
    · have hi := Nat.nth_count (p := fun k => marks k = port) hMark
      rw [← hi, hInjective.extend_apply]
      simp only [Nat.nth_mem_of_infinite hInfinite, ite_true]
    · rw [Function.extend_apply' _ _ i (by
        rintro ⟨j, rfl⟩
        exact hMark (Nat.nth_mem_of_infinite hInfinite j))]
      simp only [hMark, ite_false, Pi.zero_apply]
  rw [← hFunction]
  exact (Measure.sum_extend_zero hInjective _).symm

theorem points (arrival : ℕ → ℝ) (marks : ℕ → Bool) (port : Bool)
    (hInfinite : {n | marks n = port}.Infinite) :
    FiniteCountingWindows.natMeasure (NatRoutingPoints.select arrival marks port) =
      Measure.sum (fun i => if marks i = port then Measure.dirac (arrival i) else 0) :=
  sum_selected marks port hInfinite (fun i => Measure.dirac (arrival i))
end ButterflyQueues.NatSelectedPoints
