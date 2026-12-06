module
public import ButterflyQueues.PSCutReconstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSTraceLocation
open PSRegularTrace
open LCFSStackReversal (Action elapsed elapsed_cons)

def boundaries : List Action → List NNReal
  | [] => [0]
  | a :: rest => 0 :: (boundaries rest).map (fun t => a.duration + t)

theorem zero_mem (actions : List Action) : 0 ∈ boundaries actions := by
  cases actions <;> simp [boundaries]

theorem shifted_mem (a : Action) (actions : List Action) {t : NNReal}
    (ht : t ∈ boundaries actions) : a.duration + t ∈ boundaries (a :: actions) :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem locate {initial final : State} {actions : List Action}
    (ha : Evolution initial actions final) (t : NNReal) (hp : 0 < t)
    (ht : t < elapsed actions) (hn : t ∉ boundaries actions) :
    ∃ before after initialPart last h u,
      actions = initialPart ++ .service h :: last ∧
      Evolution initial initialPart before ∧ Flow h before after ∧ Evolution after last final ∧
      t = elapsed initialPart + u ∧ 0 < u ∧ u < h := by
  induction ha generalizing t with
  | nil state => simpa using (not_lt_of_ge (bot_le : (0 : NNReal) ≤ t)) ht
  | @cons initial middle final a actions hs tail ih =>
      by_cases he : t < a.duration
      · cases hs with
        | arrival state => simpa [Action.duration] using he
        | departure state => simpa [Action.duration] using he
        | service hf =>
            refine ⟨_, _, [], actions, _, t, rfl, Evolution.nil _, hf, tail, ?_, hp, he⟩
            simp
      · have hlt : a.duration < t := by
          apply lt_of_le_of_ne (le_of_not_gt he)
          intro hEq
          apply hn
          have hMem := shifted_mem a actions (zero_mem actions)
          simpa only [add_zero, hEq] using hMem
        have hRem : t - a.duration < elapsed actions := by
          apply (tsub_lt_iff_left (le_of_lt hlt)).mpr
          simpa only [elapsed_cons] using ht
        have hNot : t - a.duration ∉ boundaries actions := by
          intro hMem
          apply hn
          have hh := shifted_mem a actions hMem
          rwa [add_tsub_cancel_of_le hlt.le] at hh
        obtain ⟨before, after, first, last, h, u, hWord, hFirst, hFlow, hLast, hTime, hu, huh⟩ :=
          ih (t - a.duration) (tsub_pos_of_lt hlt) hRem hNot
        refine ⟨before, after, a :: first, last, h, u, ?_, Evolution.cons hs hFirst,
          hFlow, hLast, ?_, hu, huh⟩
        · simpa only [List.cons_append] using congrArg (List.cons a) hWord
        · rw [elapsed_cons, add_assoc, ← hTime, add_tsub_cancel_of_le hlt.le]
theorem reconstruct_off_boundaries {actions : List Action} (ha : Evolution [] actions [])
    (t : NNReal) (hp : 0 < t) (ht : t < elapsed actions) (hn : t ∉ boundaries actions) :
    ∃ state first last, Evolution [] first state ∧ Evolution state last [] ∧
      elapsed first = t ∧ PSFiniteReconstruction.Interior state ∧
      PSTraceSplit.Records actions first last t ∧
      PSFiniteReconstruction.reconstruct t (PSCutReconstruction.input first) = state ∧
      flip (PSFiniteReconstruction.reconstruct (elapsed last)
        (PSCutReconstruction.input (LCFSStackReversal.reverseActions last))) = state := by
  obtain ⟨before, after, initialPart, lastPart, h, u, hWord, hBefore, hFlow, hAfter, hTime, hu, huh⟩ :=
    locate ha t hp ht hn
  obtain ⟨state, hFirst, hLast, hi⟩ := PSFlowInterior.split_interior hFlow u hu huh
  let first := initialPart ++ [.service u]
  let last := .service (h - u) :: lastPart
  have hf : Evolution [] first state :=
    hBefore.append (Evolution.cons (Step.service hFirst) (Evolution.nil _))
  have hl : Evolution state last [] := Evolution.cons (Step.service hLast) hAfter
  have he : elapsed first = t := by
    simp only [first, LCFSStackReversal.elapsed_append, elapsed_cons, Action.duration,
      LCFSStackReversal.elapsed_nil, add_zero]
    exact hTime.symm
  refine ⟨state, first, last, hf, hl, he, hi, ?_, ?_, PSCutReconstruction.from_future hl hi⟩
  · intro clock
    rw [hWord, hTime]
    simp only [first, last, PSVirtualScheduleTrace.times_append, PSVirtualScheduleTrace.departures_append,
      LCFSArrivalReplay.times, PSVirtualDepartureTrace.departureTimes, List.append_nil,
      List.nil_append, add_assoc, add_tsub_cancel_of_le huh.le]
    exact ⟨trivial, trivial⟩
  · rw [← he]
    exact PSCutReconstruction.from_past hf hi
theorem ae_off_boundaries (actions : List Action) :
    ∀ᵐ t : ℝ ∂volume, ∀ s ∈ boundaries actions, t ≠ (s : ℝ) := by
  have h := (((boundaries actions).map (fun s : NNReal => (s : ℝ))).toFinset.finite_toSet).countable.ae_notMem
    (volume : Measure ℝ)
  filter_upwards [h] with t ht
  intro s hs he
  apply ht
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, he.symm⟩)

theorem ae_reconstruct {actions : List Action} (ha : Evolution [] actions []) :
    ∀ᵐ t : ℝ ∂volume, 0 < t → t < (elapsed actions : ℝ) →
    ∃ state first last, Evolution [] first state ∧ Evolution state last [] ∧
      elapsed first = t.toNNReal ∧ PSFiniteReconstruction.Interior state ∧
      PSTraceSplit.Records actions first last t.toNNReal ∧
      PSFiniteReconstruction.reconstruct t.toNNReal (PSCutReconstruction.input first) = state ∧
      flip (PSFiniteReconstruction.reconstruct (elapsed last)
        (PSCutReconstruction.input (LCFSStackReversal.reverseActions last))) = state := by
  filter_upwards [ae_off_boundaries actions] with t ht
  intro hp hh
  have hCoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ hp.le
  have hpN : (0 : NNReal) < t.toNNReal := by
    apply NNReal.coe_pos.mp
    simpa only [hCoe] using hp
  have hhN : t.toNNReal < elapsed actions := by
    apply NNReal.coe_lt_coe.mp
    simpa only [hCoe] using hh
  apply reconstruct_off_boundaries ha t.toNNReal hpN hhN
  intro hMem
  exact ht _ hMem hCoe.symm
end ButterflyQueues.PSTraceLocation