module
public import ButterflyQueues.PSNormalization
public import ButterflyQueues.LCFSArrivalReplay
public import ButterflyQueues.FiniteListFold
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSArrivalReplay
open PSServiceDynamics (State serve arrive)
open PSNormalization (Good)
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times times_ge)

def driven (clock : NNReal) (initial : State) : List NNReal → NNReal → State
  | [], endpoint => serve (endpoint - clock) initial
  | time :: rest, endpoint => driven time (arrive (time - clock) initial) rest endpoint

theorem service_shift (clock h target : NNReal) (hBound : clock + h ≤ target)
    (initial : State) (hOrder : initial.Pairwise (· ≤ ·)) :
    serve (target - (clock + h)) (serve h initial) = serve (target - clock) initial := by
  have hClock : clock ≤ target := le_self_add.trans hBound
  have hEq : h + (target - (clock + h)) = target - clock := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub hBound, NNReal.coe_sub hClock, NNReal.coe_add]
    ring
  rw [PSServiceDynamics.serve_add initial hOrder, hEq]

theorem driven_shift (clock h : NNReal) (initial : State) (hOrder : initial.Pairwise (· ≤ ·))
    (arrivals : List NNReal) (endpoint : NNReal)
    (hTimes : ∀ t ∈ arrivals, clock + h ≤ t) (hEnd : clock + h ≤ endpoint) :
    driven clock initial arrivals endpoint = driven (clock + h) (serve h initial) arrivals endpoint := by
  cases arrivals with
  | nil => exact (service_shift clock h endpoint hEnd initial hOrder).symm
  | cons time rest =>
      simp only [driven, PSServiceDynamics.arrive]
      rw [service_shift clock h time (hTimes time (List.mem_cons_self ..)) initial hOrder]

theorem driven_normalize (clock : NNReal) (initial : State) (hOrder : initial.Pairwise (· ≤ ·))
    (arrivals : List NNReal) (endpoint : NNReal) :
    driven clock (serve 0 initial) arrivals endpoint = driven clock initial arrivals endpoint := by
  cases arrivals with
  | nil => simp only [driven, PSServiceDynamics.serve_add initial hOrder, zero_add]
  | cons time rest => simp only [driven, PSServiceDynamics.arrive, PSServiceDynamics.serve_add initial hOrder, zero_add]

/-- Finite PS state reconstruction uses only the actual arrival epochs
and endpoint; explicit completion events carry no additional information. -/
theorem evolution_driven {before after : State} {actions : List Action}
    (hTrace : PSRegularTrace.Evolution before actions after) (hGood : Good before) (clock : NNReal) :
    driven clock before (times clock actions) (clock + elapsed actions) = serve 0 after := by
  induction hTrace generalizing clock with
  | nil state => simp [times, elapsed, driven]
  | @cons before middle after action actions step tail ih =>
      have hMiddle := PSNormalization.Step_preserves step hGood
      cases step with
      | @service h before middle flow =>
          simp only [times, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration]
          rw [← add_assoc, driven_shift clock h before hGood.1 _ _ (times_ge _ _) le_self_add]
          rw [PSNormalization.Flow.normalized flow hGood.1, driven_normalize _ middle hMiddle.1]
          exact ih hMiddle (clock + h)
      | arrival =>
          simp only [times, driven, tsub_self, LCFSStackReversal.elapsed_cons,
            LCFSStackReversal.Action.duration, zero_add]
          have hNormalize : arrive 0 before = serve 0 (before ++ [1]) :=
            (PSNormalization.serve_zero_append_one before).symm
          rw [hNormalize, driven_normalize _ _ hMiddle.1]
          exact ih hMiddle clock
      | departure =>
          simp only [times, LCFSStackReversal.elapsed_cons, LCFSStackReversal.Action.duration, zero_add]
          rw [← driven_normalize clock (0 :: middle) hGood.1,
            PSNormalization.serve_zero_cons_zero, driven_normalize clock middle hMiddle.1]
          exact ih hMiddle clock

/-- Two physical PS traces with the same arrivals and observation time
have exactly the same full normalized residual state. -/
theorem arrival_time_unique {initial first second : State} {a b : List Action}
    (hA : PSRegularTrace.Evolution initial a first) (hB : PSRegularTrace.Evolution initial b second)
    (hGood : Good initial) (hArrivals : times 0 a = times 0 b) (hElapsed : elapsed a = elapsed b) :
    serve 0 first = serve 0 second := by
  have hFirst := evolution_driven hA hGood 0
  have hSecond := evolution_driven hB hGood 0
  rw [hArrivals, hElapsed] at hFirst
  exact hFirst.symm.trans hSecond

def update (current : NNReal × State) (arrival : NNReal) : NNReal × State :=
  (arrival, arrive (arrival - current.1) current.2)

theorem measurable_update : Measurable (fun p : (NNReal × State) × NNReal => update p.1 p.2) :=
  measurable_snd.prodMk (PSServiceDynamics.measurable_arrive.comp
    ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd))

theorem driven_eq_fold (clock : NNReal) (initial : State) (arrivals : List NNReal) (endpoint : NNReal) :
    driven clock initial arrivals endpoint =
      serve (endpoint - (arrivals.foldl update (clock, initial)).1)
        (arrivals.foldl update (clock, initial)).2 := by
  induction arrivals generalizing clock initial with
  | nil => rfl
  | cons time rest ih => exact ih time (arrive (time - clock) initial)

abbrev Input := (NNReal × State) × (List NNReal × NNReal)

theorem measurable_driven : Measurable (fun p : Input => driven p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hFold := (FiniteListFold.measurable_fold update measurable_update).comp
    (measurable_fst.prodMk measurable_snd.fst : Measurable (fun p : Input => (p.1, p.2.1)))
  have hMeas := PSServiceDynamics.measurable_serve.comp ((measurable_snd.snd.sub hFold.fst).prodMk hFold.snd)
  have hEq : (fun p : Input => driven p.1.1 p.1.2 p.2.1 p.2.2) =
      (fun p => serve (p.2.2 - (p.2.1.foldl update p.1).1) (p.2.1.foldl update p.1).2) :=
    funext (fun p => driven_eq_fold _ _ _ _)
  rw [hEq]
  exact hMeas
end ButterflyQueues.PSArrivalReplay