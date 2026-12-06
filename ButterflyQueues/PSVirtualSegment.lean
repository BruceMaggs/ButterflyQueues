module
public import ButterflyQueues.PSVirtualResiduals
public import ButterflyQueues.PSVirtualDepartureTrace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal BigOperators
noncomputable section
namespace ButterflyQueues.PSVirtualSegment
open PSServiceDynamics PSVirtualEvolution PSVirtualResiduals
open PSRegularTrace (Evolution UnitBound)
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times)

theorem residual_eq (b s : NNReal) (hb : b ≤ s) (hl : s < b + 1) :
    1 - (s - b) = b + 1 - s := by
  have hr : s - b ≤ 1 := ((tsub_lt_iff_left hb).mpr hl).le
  apply NNReal.coe_injective
  rw [NNReal.coe_sub hr, NNReal.coe_one, NNReal.coe_sub hb,
    NNReal.coe_sub hl.le, NNReal.coe_add, NNReal.coe_one]
  ring

theorem completes_iff (b s v : NNReal) (hb : b ≤ s) (hl : s < b + 1) :
    1 - (s - b) ≤ v ↔ b + 1 ≤ s + v := by
  rw [residual_eq b s hb hl, tsub_le_iff_right]
  exact Iff.rfl.trans (by rw [add_comm v s])

theorem filtered_residuals (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (s v : NNReal)
    (hb : ∀ b ∈ born, b ≤ s) :
    (serve 0 (residuals born s)).filter (fun r => r ≤ v) =
      ((live born s).filter (fun b => b + 1 ≤ s + v)).map (fun b => 1 - (s - b)) := by
  rw [normalized_residuals born ho s hb, List.filter_map]
  congr 1
  apply List.filter_congr
  intro b h
  have hmem : b ∈ born := List.mem_of_mem_filter h
  have hl : s < b + 1 := of_decide_eq_true (List.mem_filter.mp h).2
  change decide (1 - (s - b) ≤ v) = decide (b + 1 ≤ s + v)
  simp only [completes_iff b s v (hb b hmem) hl]

/-- A virtual no-arrival interval is an actual physical PS trace, and
its complete departure list consists exactly of the old jobs whose unit
virtual lifetimes end in that interval. -/
theorem interval_trace (born : List NNReal) (ho : born.Pairwise (· ≤ ·)) (s v : NNReal)
    (hb : ∀ b ∈ born, b ≤ s) :
    ∃ actions : List Action,
      Evolution (serve 0 (residuals born s)) actions (serve 0 (residuals born (s + v))) ∧
      elapsed actions = clock born (s + v) - clock born s ∧
      (∀ t, times t actions = []) ∧
      PSVirtualDepartureTrace.departureTimes (clock born s) actions =
        ((live born s).filter (fun b => b + 1 ≤ s + v)).map (fun b => clock born (b + 1)) := by
  let R := serve 0 (residuals born s)
  have hOrder : R.Pairwise (· ≤ ·) := serve_ordered 0 (residuals_ordered ho s)
  have hUnit : UnitBound R := by
    apply serve_bound 0 1 (residuals born s)
    intro r hr
    obtain ⟨b, hmem, rfl⟩ := List.mem_map.mp hr
    exact tsub_le_self
  obtain ⟨actions, hActions, he, hd, ha⟩ := PSVirtualDepartureTrace.service_trace R.length R le_rfl hOrder hUnit v
  have hSpent : clock born (s + v) - clock born s = spent v R := by
    rw [clock_add born s v hb, add_tsub_cancel_left]
    exact (spent_normalize _ (residuals_ordered ho s) v).symm
  have hAfter := serve_interval ho s v hb
  rw [hSpent] at hAfter
  refine ⟨actions, ?_, he.trans hSpent.symm, ha, ?_⟩
  · rwa [hAfter] at hActions
  · rw [hd, filtered_residuals born ho s v hb, List.map_map]
    apply List.map_congr_left
    intro b h
    have hLive := (List.mem_filter.mp h).1
    have hBorn : b ∈ born := List.mem_of_mem_filter hLive
    have hl : s < b + 1 := of_decide_eq_true (List.mem_filter.mp hLive).2
    exact clock_completion born ho s b hb hl (hb b hBorn)
end ButterflyQueues.PSVirtualSegment