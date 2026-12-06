module
public import ButterflyQueues.PSBusyTraceValidity
public import ButterflyQueues.PSRawCycles
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace ButterflyQueues.PSWordComposition
open PSRegularTrace
open LCFSStackReversal (Action elapsed)
open LCFSArrivalReplay (times)
open PSVirtualDepartureTrace (departureTimes)

theorem times_shift (actions : List Action) (clock offset : NNReal) :
    times (offset + clock) actions = (times clock actions).map (fun t => offset + t) := by
  induction actions generalizing clock with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [times, add_assoc, ih]

theorem departures_shift (actions : List Action) (clock offset : NNReal) :
    departureTimes (offset + clock) actions =
      (departureTimes clock actions).map (fun t => offset + t) := by
  induction actions generalizing clock with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [departureTimes, add_assoc, ih]

def realCount (xs : List NNReal) : Measure ℝ :=
  FiniteCounting.counting (xs.map (fun t : NNReal => (t : ℝ)))
def shift (t : NNReal) (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => (t : ℝ) + x)

theorem realCount_shift (xs : List NNReal) (t : NNReal) :
    realCount (xs.map (fun x => t + x)) = shift t (realCount xs) := by
  unfold realCount shift
  rw [← FiniteCounting.counting_map _ _ (show Measurable (fun x : ℝ => (t : ℝ) + x) from by fun_prop)]
  simp only [List.map_map, Function.comp_def, NNReal.coe_add]

theorem realCount_append (xs ys : List NNReal) :
    realCount (xs ++ ys) = realCount xs + realCount ys := by
  simp only [realCount, List.map_append, PSVirtualTraceClock.counting_append]

def Realizes (duration : NNReal) (arrivals departures : Measure ℝ) : Prop :=
  ∃ a : List Action, Evolution [] a [] ∧ elapsed a = duration ∧
    realCount (times 0 a) = arrivals ∧ realCount (departureTimes 0 a) = departures

theorem busy {v : PSBusyTrace.Trace} (hv : PSBusyTraceValidity.Valid v) :
    Realizes v.1 (v.2.map Prod.fst) (v.2.map Prod.snd) := hv

theorem idle (t : NNReal) : Realizes t 0 0 := by
  refine ⟨[.service t], Evolution.cons (Step.service (Flow.idle t)) (Evolution.nil _), ?_, ?_, ?_⟩
  · simp [Action.duration]
  · simp [times, realCount, FiniteCounting.counting]
  · simp [departureTimes, realCount, FiniteCounting.counting]

theorem append {a b : NNReal} {ai ad bi bd : Measure ℝ}
    (ha : Realizes a ai ad) (hb : Realizes b bi bd) :
    Realizes (a + b) (ai + shift a bi) (ad + shift a bd) := by
  obtain ⟨first, hFirst, heFirst, hiFirst, hdFirst⟩ := ha
  obtain ⟨last, hLast, heLast, hiLast, hdLast⟩ := hb
  refine ⟨first ++ last, hFirst.append hLast, ?_, ?_, ?_⟩
  · rw [LCFSStackReversal.elapsed_append, heFirst, heLast]
  · rw [PSVirtualScheduleTrace.times_append, zero_add, realCount_append, hiFirst, heFirst]
    have hs := times_shift last 0 a
    rw [add_zero] at hs
    rw [hs, realCount_shift, hiLast]
  · rw [PSVirtualScheduleTrace.departures_append, zero_add, realCount_append, hdFirst, heFirst]
    have hs := departures_shift last 0 a
    rw [add_zero] at hs
    rw [hs, realCount_shift, hdLast]
abbrev Block := PSBusyTrace.Trace × NNReal

def duration : List Block → NNReal
  | [] => 0
  | block :: rest => block.2 + block.1.1 + duration rest

def arrivals : List Block → Measure ℝ
  | [] => 0
  | block :: rest => shift block.2 (block.1.2.map Prod.fst) +
      shift (block.2 + block.1.1) (arrivals rest)

def departures : List Block → Measure ℝ
  | [] => 0
  | block :: rest => shift block.2 (block.1.2.map Prod.snd) +
      shift (block.2 + block.1.1) (departures rest)

theorem concatenate (blocks : List Block)
    (hv : ∀ block ∈ blocks, PSBusyTraceValidity.Valid block.1) :
    Realizes (duration blocks) (arrivals blocks) (departures blocks) := by
  induction blocks with
  | nil => exact idle 0
  | cons block rest ih =>
      have hHead := append (idle block.2) (busy (hv block (by simp)))
      simp only [zero_add] at hHead
      have hTail := ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))
      exact append hHead hTail
def indexed (data : PSRawCycles.Base) (indices : List ℤ) : List Block :=
  indices.map (fun i => (PSRawBusy.record (data.1 i), data.2 (i - 1)))

theorem sample_concatenation {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PSRawCycles.sampleLaw rate, ∀ indices : List ℤ,
      Realizes (duration (indexed pair.1 indices)) (arrivals (indexed pair.1 indices))
        (departures (indexed pair.1 indices)) := by
  filter_upwards [PSRawCycles.sample_valid hr hRate] with pair hp
  intro indices
  apply concatenate
  intro block hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  exact hp i
end ButterflyQueues.PSWordComposition