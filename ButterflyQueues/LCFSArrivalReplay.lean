module
public import ButterflyQueues.LCFSRegularTrace
public import Mathlib.Data.List.Basic
public import ButterflyQueues.FiniteCountingUniqueness

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSArrivalReplay
open LCFSResidualStack LCFSStackReversal LCFSRegularTrace

def times (clock : ℝ≥0) : List Action → List ℝ≥0
  | [] => []
  | .service h :: actions => times (clock + h) actions
  | .arrival :: actions => clock :: times clock actions
  | .departure :: actions => times clock actions

/-- Replay from an initial state using only absolute arrival epochs and
an observation endpoint; completion events are computed by service. -/
def driven (clock : ℝ≥0) (initial : State) : List ℝ≥0 → ℝ≥0 → State
  | [], endpoint => serve (endpoint - clock) initial
  | time :: rest, endpoint => driven time (arrive (time - clock) initial) rest endpoint

theorem times_ge (clock : ℝ≥0) (actions : List Action) : ∀ t ∈ times clock actions, clock ≤ t := by
  induction actions generalizing clock with
  | nil => simp [times]
  | cons action actions ih =>
    cases action with
    | service h =>
      intro t ht
      exact le_self_add.trans (ih (clock + h) t ht)
    | arrival =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact ih clock t ht
    | departure => exact ih clock

theorem service_shift (clock h target : ℝ≥0) (hBound : clock + h ≤ target) (initial : State) :
    serve (target - (clock + h)) (serve h initial) = serve (target - clock) initial := by
  have hClock : clock ≤ target := le_self_add.trans hBound
  have hEq : h + (target - (clock + h)) = target - clock := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub hBound, NNReal.coe_sub hClock, NNReal.coe_add]
    ring
  rw [serve_add, hEq]

theorem driven_shift (clock h : ℝ≥0) (initial : State) (arrivals : List ℝ≥0) (endpoint : ℝ≥0)
    (hTimes : ∀ t ∈ arrivals, clock + h ≤ t) (hEnd : clock + h ≤ endpoint) :
    driven clock initial arrivals endpoint = driven (clock + h) (serve h initial) arrivals endpoint := by
  cases arrivals with
  | nil => exact (service_shift clock h endpoint hEnd initial).symm
  | cons time rest =>
    simp only [driven, arrive]
    rw [service_shift clock h time (hTimes time (List.mem_cons_self ..))]

theorem normalize_serve (h : ℝ≥0) (stack : State) : serve 0 (serve h stack) = serve h stack := by
  rw [serve_add, add_zero]

theorem replay_eq_driven (initial : State) (clock : ℝ≥0) (actions : List Action)
    (hInitial : serve 0 initial = initial) :
    replay initial actions = driven clock initial (times clock actions) (clock + elapsed actions) := by
  induction actions generalizing initial clock with
  | nil => simpa only [replay, times, driven, elapsed_nil, add_zero, tsub_self] using hInitial.symm
  | cons action actions ih =>
    cases action with
    | service h =>
      simp only [replay, execute, times, elapsed_cons, Action.duration]
      rw [ih (serve h initial) (clock + h) (normalize_serve h initial), ← add_assoc]
      exact (driven_shift clock h initial (times (clock + h) actions) (clock + h + elapsed actions)
        (times_ge (clock + h) actions) le_self_add).symm
    | arrival =>
      simpa only [replay, execute, times, driven, tsub_self, elapsed_cons, Action.duration, zero_add]
        using ih (arrive 0 initial) clock (by simp [arrive, LCFSResidualStack.serve])
    | departure =>
      simpa only [replay, execute, times, elapsed_cons, Action.duration, zero_add] using ih initial clock hInitial

/-- Arrival epochs and total elapsed time determine the full normalized
final stack of every regular trace. -/
theorem normalized_unique {initial a b : State} {first second : List Action}
    (hFirst : REvolution initial first a) (hSecond : REvolution initial second b)
    (hTimes : times 0 first = times 0 second) (hElapsed : elapsed first = elapsed second) :
    serve 0 a = serve 0 b := by
  rw [← hFirst.replay, ← hSecond.replay, replay_eq_driven _ 0 first (normalize_serve 0 initial),
    replay_eq_driven _ 0 second (normalize_serve 0 initial),
    hTimes, hElapsed]

/-- At observation cuts away from boundary events, equality concerns the
actual full stacks, without a normalization or population-only projection. -/
theorem state_unique {initial a b : State} {first second : List Action}
    (hFirst : REvolution initial first a) (hSecond : REvolution initial second b)
    (hA : Interior a) (hB : Interior b)
    (hTimes : times 0 first = times 0 second) (hElapsed : elapsed first = elapsed second) : a = b := by
  have h := normalized_unique hFirst hSecond hTimes hElapsed
  rwa [hA.normalize, hB.normalize] at h


def observedArrivals (events : List LCFSTimedReversal.Event) : List ℝ :=
  events.filterMap (fun event => if event.2 then some event.1 else none)

/-- Arrival epochs extracted from the timed trace are exactly the epochs
used by the arrival-only interpreter. -/
theorem observed_times (clock : ℝ≥0) (actions : List Action) :
    observedArrivals (LCFSTimedReversal.observe clock actions) =
      (times clock actions).map (fun t : ℝ≥0 => (t : ℝ)) := by
  induction actions generalizing clock with
  | nil => rfl
  | cons action actions ih =>
    cases action with
    | service h =>
      simpa only [observedArrivals, LCFSTimedReversal.observe, LCFSTimedReversal.emissions,
        List.nil_append, Action.duration, times, NNReal.coe_add] using ih (clock + h)
    | arrival =>
      simpa [observedArrivals, LCFSTimedReversal.observe, LCFSTimedReversal.emissions,
        Action.duration, times] using congrArg (List.cons (clock : ℝ)) (ih clock)
    | departure =>
      simpa [observedArrivals, LCFSTimedReversal.observe, LCFSTimedReversal.emissions,
        Action.duration, times] using ih clock

/-- Full-state uniqueness stated in terms of the observable timed arrival
stream, without retaining the unobservable service-segment decomposition. -/
theorem state_unique_of_observed {initial a b : State} {first second : List Action}
    (hFirst : REvolution initial first a) (hSecond : REvolution initial second b)
    (hA : Interior a) (hB : Interior b)
    (hTimes : observedArrivals (LCFSTimedReversal.observe 0 first) =
      observedArrivals (LCFSTimedReversal.observe 0 second))
    (hElapsed : elapsed first = elapsed second) : a = b := by
  apply state_unique hFirst hSecond hA hB ?_ hElapsed
  apply NNReal.coe_injective.list_map
  have hFirstTimes := observed_times (0 : ℝ≥0) first
  have hSecondTimes := observed_times (0 : ℝ≥0) second
  simp only [NNReal.coe_zero] at hFirstTimes hSecondTimes
  rw [← hFirstTimes, ← hSecondTimes]
  exact hTimes

/-- A queue replayed from the reflected departures of a completed finite
busy suffix has exactly the complemented full stack at the original cut.
The state identity is a conclusion, not a reversal hypothesis. -/
theorem finite_reverse_state {original reversed : State} {suffix candidate : List Action}
    (hSuffix : REvolution original suffix []) (hCandidate : REvolution [] candidate reversed)
    (hOriginal : Interior original) (hReversed : Interior reversed)
    (hInput : observedArrivals (LCFSTimedReversal.observe 0 candidate) =
      observedArrivals ((LCFSTimedReversal.observe 0 suffix).reverse.map
        (LCFSTimedReversal.reflect (elapsed suffix))))
    (hElapsed : elapsed candidate = elapsed suffix) : reversed = flip original := by
  have hReverseSuffix : REvolution [] (reverseActions suffix) (flip original) := hSuffix.reversed
  apply state_unique_of_observed hCandidate hReverseSuffix hReversed hOriginal.flip
  · rwa [LCFSTimedReversal.observe_reverse]
  · rwa [LCFSTimedReversal.elapsed_reverse]

theorem times_sorted (clock : ℝ≥0) (actions : List Action) : (times clock actions).SortedLE := by
  apply List.sortedLE_iff_pairwise.mpr
  induction actions generalizing clock with
  | nil => exact List.Pairwise.nil
  | cons action actions ih =>
    cases action with
    | service h => exact ih (clock + h)
    | arrival => exact List.pairwise_cons.mpr ⟨times_ge clock actions, ih clock⟩
    | departure => exact ih clock

theorem observed_sorted (clock : ℝ≥0) (actions : List Action) :
    (observedArrivals (LCFSTimedReversal.observe clock actions)).SortedLE := by
  rw [observed_times]
  apply List.sortedLE_iff_pairwise.mpr
  exact List.Pairwise.map (fun t : ℝ≥0 => (t : ℝ)) (fun _ _ h => h) (times_sorted clock actions).pairwise

/-- The driving input can be supplied as an unlabeled point measure:
sorting recovers the arrival epochs without attaching fixed packet ranks. -/
theorem state_unique_of_arrival_measure {initial a b : State} {first second : List Action}
    (hFirst : REvolution initial first a) (hSecond : REvolution initial second b)
    (hA : Interior a) (hB : Interior b)
    (hInput : FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 first)) =
      FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 second)))
    (hElapsed : elapsed first = elapsed second) : a = b := by
  apply state_unique_of_observed hFirst hSecond hA hB ?_ hElapsed
  apply FiniteCountingUniqueness.sorted_eq_of_counting_eq ?_ ?_ hInput
  · exact observed_sorted 0 first
  · exact observed_sorted 0 second

/-- Finite full-state reversal driven by the reflected departure point
measure. Arrival identities and service-segment decompositions are absent
from the matching assumption. -/
theorem finite_reverse_state_measure {original reversed : State} {suffix candidate : List Action}
    (hSuffix : REvolution original suffix []) (hCandidate : REvolution [] candidate reversed)
    (hOriginal : Interior original) (hReversed : Interior reversed)
    (hInput : FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 candidate)) =
      FiniteCounting.counting (observedArrivals ((LCFSTimedReversal.observe 0 suffix).reverse.map
        (LCFSTimedReversal.reflect (elapsed suffix)))))
    (hElapsed : elapsed candidate = elapsed suffix) : reversed = flip original := by
  have hReverseSuffix : REvolution [] (reverseActions suffix) (flip original) := hSuffix.reversed
  apply state_unique_of_arrival_measure hCandidate hReverseSuffix hReversed hOriginal.flip
  · rwa [LCFSTimedReversal.observe_reverse]
  · rwa [LCFSTimedReversal.elapsed_reverse]
end ButterflyQueues.LCFSArrivalReplay
