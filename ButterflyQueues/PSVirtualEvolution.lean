module
public import ButterflyQueues.PSVirtualService
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualEvolution
open PSServiceDynamics

def clock (births : List NNReal) (s : NNReal) : NNReal :=
  (births.map (fun b => min 1 (s - b))).sum

def residuals (births : List NNReal) (s : NNReal) : State :=
  births.map (fun b => 1 - (s - b))

theorem min_add (r a b : NNReal) : min r (a + b) = min r a + min (r - a) b := by
  rw [← tsub_tsub_eq_min r (a + b), ← tsub_tsub_eq_min r a,
    ← tsub_tsub_eq_min (r - a) b, ← tsub_tsub]
  exact (tsub_add_tsub_cancel (tsub_le_self : r - a ≤ r)
    (tsub_le_self : r - a - b ≤ r - a)).symm

theorem clock_add (births : List NNReal) (s v : NNReal)
    (hb : ∀ b ∈ births, b ≤ s) :
    clock births (s + v) = clock births s + spent v (residuals births s) := by
  induction births with
  | nil => simp [clock, spent, residuals]
  | cons b rest ih =>
      have hbs := hb b (by simp)
      have hbr : ∀ b ∈ rest, b ≤ s := fun b h => hb b (by simp [h])
      simp only [clock, List.map_cons, List.sum_cons] at ih ⊢
      rw [← tsub_add_eq_add_tsub hbs, min_add, ih hbr]
      simp only [residuals, spent, List.map_cons, List.sum_cons, List.map_map]
      ring

theorem residuals_drain (births : List NNReal) (s v : NNReal)
    (hb : ∀ b ∈ births, b ≤ s) :
    drain v (residuals births s) = residuals births (s + v) := by
  simp only [drain, residuals, List.map_map]
  apply List.map_congr_left
  intro b h
  rw [← tsub_add_eq_add_tsub (hb b h)]
  exact tsub_tsub _ _ _

theorem residuals_ordered {births : List NNReal} (hb : births.Pairwise (· ≤ ·)) (s : NNReal) :
    (residuals births s).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  exact hb.imp (fun h => tsub_le_tsub_left (tsub_le_tsub_left h s) 1)

/-- The causal PS evaluator follows the virtual residual clock through
an entire interval, including all departures inside that interval. -/
theorem serve_interval {births : List NNReal} (hOrder : births.Pairwise (· ≤ ·))
    (s v : NNReal) (hb : ∀ b ∈ births, b ≤ s) :
    serve (clock births (s + v) - clock births s) (serve 0 (residuals births s)) =
      serve 0 (residuals births (s + v)) := by
  have hr := residuals_ordered hOrder s
  rw [clock_add births s v hb, add_tsub_cancel_left,
    PSServiceDynamics.serve_add _ hr, zero_add,
    serve_spent (residuals births s).length _ le_rfl hr, residuals_drain births s v hb]

theorem residuals_arrival (births : List NNReal) (s : NNReal) :
    residuals (births ++ [s]) s = residuals births s ++ [1] := by
  simp [residuals]

/-- A virtual birth appends exactly the unit residual used by the actual
arrival update, after the intervening physical PS service. -/
theorem arrival_interval {births : List NNReal} (hOrder : births.Pairwise (· ≤ ·))
    (s v : NNReal) (hb : ∀ b ∈ births, b ≤ s) :
    arrive (clock births (s + v) - clock births s) (serve 0 (residuals births s)) =
      serve 0 (residuals (births ++ [s + v]) (s + v)) := by
  rw [arrive, serve_interval hOrder s v hb, residuals_arrival,
    PSNormalization.serve_zero_append_one]
end ButterflyQueues.PSVirtualEvolution