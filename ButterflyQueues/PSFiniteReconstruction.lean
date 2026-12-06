module
public import ButterflyQueues.PSArrivalReplay
public import ButterflyQueues.LCFSFiniteReconstruction
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSFiniteReconstruction
open PSServiceDynamics (State serve)
open PSRegularTrace (flip)
open PSNormalization (Good)
open PSArrivalReplay
open LCFSArrivalReplay (observedArrivals observed_sorted observed_times)

/-- Finite point-input reconstruction, with completion times computed
by the concrete PS service evaluator. -/
def reconstruct (T : NNReal) (μ : Measure ℝ) : State :=
  driven 0 [] ((FinitePointDecoder.decode μ).map Real.toNNReal) T

theorem measurable_reconstruct (T : NNReal) : Measurable (reconstruct T) := by
  have hList : Measurable (fun μ : Measure ℝ => (FinitePointDecoder.decode μ).map Real.toNNReal) :=
    FiniteListSpace.measurable_map _ FinitePointDecoder.measurable_decode _
      (measurable_real_toNNReal.comp measurable_snd)
  exact measurable_driven.comp ((measurable_const.prodMk measurable_const).prodMk
    (hList.prodMk measurable_const))

theorem reconstruct_trace {actions : List LCFSStackReversal.Action} {final : State}
    (hTrace : PSRegularTrace.Evolution [] actions final) :
    reconstruct (LCFSStackReversal.elapsed actions)
      (FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 actions))) = serve 0 final := by
  unfold reconstruct
  have hSorted := observed_sorted (0 : NNReal) actions
  simp only [NNReal.coe_zero] at hSorted
  rw [FinitePointDecoder.decode_counting _ hSorted]
  have hTimes := observed_times (0 : NNReal) actions
  simp only [NNReal.coe_zero] at hTimes
  rw [hTimes, List.map_map]
  have hId : Real.toNNReal ∘ (fun t : NNReal => (t : ℝ)) = id := funext (fun _ => Real.toNNReal_coe)
  rw [hId, List.map_id]
  have hRun := evolution_driven hTrace (by simp [Good, PSRegularTrace.UnitBound]) 0
  simpa only [zero_add] using hRun

theorem measurable_reverse : Measurable (List.reverse : State → State) := by
  have hCons : Measurable (fun data : State × NNReal => data.2 :: data.1) :=
    FiniteListSpace.measurable_cons.comp (measurable_snd.prodMk measurable_fst)
  have hm := (FiniteListFold.measurable_fold (fun acc : State => fun r : NNReal => r :: acc) hCons).comp
    (show Measurable (fun state : State => (([] : State), state)) from measurable_const.prodMk measurable_id)
  simp only [Function.comp_def] at hm
  convert hm using 1
  funext state
  apply List.reverse_injective
  rw [List.reverse_reverse, List.reverse_foldl]

theorem measurable_flip : Measurable flip :=
  FiniteListSpace.measurable_map _ measurable_reverse _
    (LCFSStackReversal.measurable_complement.comp measurable_snd)

theorem flip_good {state : State} (hg : Good state) : Good (flip state) := by
  constructor
  · induction state with
    | nil => simp
    | cons r rest ih =>
        have hRest : Good rest := ⟨(List.pairwise_cons.mp hg.1).2,
          fun x hx => hg.2 x (List.mem_cons_of_mem _ hx)⟩
        have hRestFlip := ih hRest
        rw [PSRegularTrace.flip_cons]
        apply List.pairwise_append.mpr
        refine ⟨hRestFlip, by simp, ?_⟩
        intro x hx y hy
        have hy : y = LCFSStackReversal.complement r := by simpa using hy
        subst y
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        have hzRest := List.mem_reverse.mp hz
        rw [LCFSStackReversal.complement, ite_eq_left (hRest.2 z hzRest),
          LCFSStackReversal.complement, ite_eq_left (hg.2 r (by simp))]
        exact tsub_le_tsub_left ((List.pairwise_cons.mp hg.1).1 z hzRest) 1
  · exact PSRegularTrace.flip_unit hg.2

def Interior (state : State) : Prop := ∀ r ∈ state, 0 < r ∧ r < 1

theorem flip_interior {state : State} (hi : Interior state) : Interior (flip state) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hPos, hOne⟩ := hi x (List.mem_reverse.mp hx)
  rw [LCFSStackReversal.complement, ite_eq_left hOne.le]
  exact ⟨tsub_pos_of_lt hOne, tsub_lt_self zero_lt_one hPos⟩

def windowState (T : NNReal) (μ : Measure ℝ) : State :=
  flip (reconstruct T (LCFSFiniteReconstruction.windowInput T μ))

theorem measurable_windowState (T : NNReal) : Measurable (windowState T) :=
  measurable_flip.comp ((measurable_reconstruct T).comp (LCFSFiniteReconstruction.measurable_windowInput T))

/-- A completed physical PS suffix determines its full initial residual
state from its departure point measure alone. -/
theorem window_state_of_completed_trace {original : State} {suffix : List LCFSStackReversal.Action}
    (hTrace : PSRegularTrace.Evolution original suffix []) (hGood : Good original) (hInterior : Interior original)
    (μ : Measure ℝ)
    (hDepartures : μ.restrict (Set.Ioc 0 (LCFSStackReversal.elapsed suffix : ℝ)) =
      FiniteCounting.counting (LCFSFiniteReconstruction.observedDepartures (LCFSTimedReversal.observe 0 suffix))) :
    windowState (LCFSStackReversal.elapsed suffix) μ = original := by
  unfold windowState LCFSFiniteReconstruction.windowInput
  rw [hDepartures, ← LCFSFiniteReconstruction.reflected_counting, ← LCFSTimedReversal.observe_reverse]
  have hReverse : PSRegularTrace.Evolution [] (LCFSStackReversal.reverseActions suffix) (flip original) := hTrace.reversed
  rw [← LCFSTimedReversal.elapsed_reverse suffix, reconstruct_trace hReverse]
  rw [PSServiceDynamics.serve_zero (fun r hr => (flip_interior hInterior r hr).1), PSRegularTrace.flip_involutive]
end ButterflyQueues.PSFiniteReconstruction