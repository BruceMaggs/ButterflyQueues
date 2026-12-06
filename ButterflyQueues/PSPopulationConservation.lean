module
public import ButterflyQueues.PSTimedRecords
public import ButterflyQueues.RealRationalCounts
public import ButterflyQueues.PSTimedTraceSplit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSPopulationConservation
open PSRegularTrace PSTimedRecords
open LCFSStackReversal (Action)
open LCFSTimedReversal (observe emissions)

/-- Exact job accounting on every physical PS trace, including an
arbitrary nonempty initial and final residual state. -/
theorem balance {before after : State} {actions : List Action}
    (ha : Evolution before actions after) (clock : ℝ) :
    before.length + (selected true (observe clock actions)).length =
      after.length + (selected false (observe clock actions)).length := by
  induction ha generalizing clock with
  | nil => simp [observe, selected, LCFSArrivalReplay.observedArrivals,
      LCFSFiniteReconstruction.observedDepartures]
  | cons step tail ih =>
    cases step with
    | service hf =>
      cases hf <;> simpa [observe, emissions, Action.duration] using ih _
    | arrival state =>
      have h := ih clock
      simp only [List.length_append, List.length_singleton] at h
      simp [observe, emissions, Action.duration, selected,
        LCFSArrivalReplay.observedArrivals, LCFSFiniteReconstruction.observedDepartures,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at h ⊢
      omega
    | departure state =>
      have h := ih clock
      simp [observe, emissions, Action.duration, selected,
        LCFSArrivalReplay.observedArrivals, LCFSFiniteReconstruction.observedDepartures,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at h ⊢
      omega

theorem measure_balance {before after : State} {actions : List Action}
    (ha : Evolution before actions after) (clock : ℝ) :
    (before.length : ENNReal) + recordMeasure true clock actions univ =
      (after.length : ENNReal) + recordMeasure false clock actions univ := by
  simp only [recordMeasure, RealRationalCounts.counting_univ]
  exact_mod_cast balance ha clock

/-- At an interior observation cut, arrival-only reconstruction has
exactly the population dictated by both event-count marginals. This is
the finite-window accounting bridge for the stationary PS path model. -/
theorem reconstructed_cut_balance {actions : List Action}
    (ha : Evolution [] actions []) (clock : ℝ) (cut : NNReal)
    (hPos : 0 < cut) (hLt : cut < LCFSStackReversal.elapsed actions)
    (hCut : cut ∉ PSTraceLocation.boundaries actions)
    (hStart : ∀ arrival : Bool, clock ∉ selected arrival (observe clock actions)) :
    let input := ((recordMeasure true clock actions).restrict (Ioc clock (clock + cut))).map
      (fun x : ℝ => x - clock)
    ((PSFiniteReconstruction.reconstruct cut input).length : ENNReal) +
      recordMeasure false clock actions (Ioc clock (clock + cut)) =
        recordMeasure true clock actions (Ioc clock (clock + cut)) := by
  dsimp only
  obtain ⟨state, first, last, hFirst, hLast, heFirst, heLast, hi, hTimed⟩ :=
    PSTimedTraceSplit.split_interior ha cut hPos hLt hCut
  have hPrefix (arrival : Bool) :
      (recordMeasure arrival clock actions).restrict (Ioc clock (clock + cut)) =
        recordMeasure arrival clock first := by
    have h := trace_window arrival clock actions [] actions first last 0 cut
      (by intro c; simp [observe]) hTimed rfl heFirst
      (by simpa using hStart arrival)
      (by simpa using no_selected_at_cut arrival clock actions cut hCut)
    simpa using h
  have hInput : ((recordMeasure true clock actions).restrict (Ioc clock (clock + cut))).map
      (fun x : ℝ => x - clock) = PSCutReconstruction.input first := by
    rw [hPrefix true]
    change (recordMeasure true clock first).map (fun x : ℝ => x - clock) =
      recordMeasure true 0 first
    simpa only [sub_eq_add_neg, add_neg_cancel] using
      (recordMeasure_shift true clock (-clock) first).symm
  have hState : PSFiniteReconstruction.reconstruct cut
      (((recordMeasure true clock actions).restrict (Ioc clock (clock + cut))).map
        (fun x : ℝ => x - clock)) = state := by
    rw [hInput, ← heFirst]
    exact PSCutReconstruction.from_past hFirst hi
  rw [hState]
  have hMass (arrival : Bool) : recordMeasure arrival clock actions (Ioc clock (clock + cut)) =
      recordMeasure arrival clock first univ := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) (hPrefix arrival)
    simpa only [Measure.restrict_apply_univ] using h
  rw [hMass false, hMass true]
  simpa only [List.length_nil, Nat.cast_zero, zero_add] using (measure_balance hFirst clock).symm
end ButterflyQueues.PSPopulationConservation
