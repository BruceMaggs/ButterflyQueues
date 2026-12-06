module
public import ButterflyQueues.PSFlowInterior
public import ButterflyQueues.PSTraceSplit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSCutReconstruction
open PSRegularTrace
open LCFSStackReversal (Action elapsed reverseActions)
open PSFiniteReconstruction (reconstruct Interior)

def input (actions : List Action) : Measure ℝ :=
  FiniteCounting.counting (LCFSArrivalReplay.observedArrivals (LCFSTimedReversal.observe 0 actions))

theorem from_past {actions : List Action} {state : State}
    (ha : Evolution [] actions state) (hi : Interior state) :
    reconstruct (elapsed actions) (input actions) = state := by
  rw [input, PSFiniteReconstruction.reconstruct_trace ha]
  exact PSServiceDynamics.serve_zero (fun r hr => (hi r hr).1)

theorem from_future {actions : List Action} {state : State}
    (ha : Evolution state actions []) (hi : Interior state) :
    flip (reconstruct (elapsed actions) (input (reverseActions actions))) = state := by
  have hr : Evolution [] (reverseActions actions) (flip state) := ha.reversed
  rw [← LCFSTimedReversal.elapsed_reverse actions,
    from_past hr (PSFiniteReconstruction.flip_interior hi), flip_involutive]

theorem service_cut {before after : State} {initialPart suffix : List Action} {h : NNReal}
    (hPrefix : Evolution [] initialPart before) (hFlow : Flow h before after)
    (hSuffix : Evolution after suffix []) (t : NNReal) (ht : 0 < t) (hh : t < h) :
    ∃ state first last, Evolution [] first state ∧ Evolution state last [] ∧
      elapsed first = elapsed initialPart + t ∧
      elapsed last = h - t + elapsed suffix ∧ Interior state ∧
      reconstruct (elapsed first) (input first) = state ∧
      flip (reconstruct (elapsed last) (input (reverseActions last))) = state := by
  obtain ⟨state, hFirst, hLast, hi⟩ := PSFlowInterior.split_interior hFlow t ht hh
  let first := initialPart ++ [.service t]
  let last := .service (h - t) :: suffix
  have hf : Evolution [] first state :=
    hPrefix.append (Evolution.cons (Step.service hFirst) (Evolution.nil _))
  have hl : Evolution state last [] := Evolution.cons (Step.service hLast) hSuffix
  refine ⟨state, first, last, hf, hl, ?_, ?_, hi, from_past hf hi, from_future hl hi⟩
  · simp [first, LCFSStackReversal.elapsed_append, Action.duration]
  · simp [last, Action.duration]
end ButterflyQueues.PSCutReconstruction