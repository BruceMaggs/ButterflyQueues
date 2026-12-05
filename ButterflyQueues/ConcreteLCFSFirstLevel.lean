module
public import ButterflyQueues.LCFSDepartureRanks
public import ButterflyQueues.FirstLevelServiceConversion
import all ButterflyQueues.FifoNetwork
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.ConcreteLCFSFirstLevel
open BilateralRenewal Butterfly

/-- A physical empty-start LCFS queue on a regular unit-work input.
Its two-sided gap extension is empty just before its first arrival;
the actual chronological explorer supplies its departures. -/
structure Active (arrival : ℕ → ArrivalTime) where
  gaps : Gaps
  offset : ℝ
  offset_nonneg : 0 ≤ offset
  positive : ∀ i, 0 < (gaps i : ℝ)
  future : Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop
  stable : TwoSidedFifo.BackwardStable (anchor gaps)
  empty : TwoSidedFifo.waiting (anchor gaps) 0 = 0
  clears : ∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k
  input_eq : ∀ n, arrival n = (anchor gaps (n : ℤ) + offset : ArrivalTime)

/-- The empty alternative covers zero-rate output ports exactly. -/
inductive Queue (arrival : ℕ → ArrivalTime) where
  | empty (input_eq : ∀ n, arrival n = ⊤)
  | active (model : Active arrival)

def output {arrival : ℕ → ArrivalTime} (queue : Queue arrival) : ℕ → ArrivalTime :=
  match queue with
  | .empty _ => fun _ => ⊤
  | .active model => fun k => LCFSDepartureRanks.departure model.gaps k + (model.offset : ArrivalTime)

theorem fifo_le {arrival : ℕ → ArrivalTime} (queue : Queue arrival) (k : ℕ) :
    fifoDepartureTime arrival k ≤ output queue k := by
  cases queue with
  | empty hInput => exact le_top
  | active model =>
    conv_lhs => rw [show arrival = (fun n : ℕ => (anchor model.gaps (n : ℤ) + model.offset : ArrivalTime))
      from funext model.input_eq]
    exact LCFSDepartureRanks.fifo_le_shifted_departure model.gaps model.positive model.future
      model.stable model.empty model.clears model.offset model.offset_nonneg k

theorem output_monotone {arrival : ℕ → ArrivalTime} (queue : Queue arrival) :
    Monotone (output queue) := by
  cases queue with
  | empty hInput => exact monotone_const
  | active model =>
    exact (LCFSDepartureRanks.departure_monotone model.gaps model.positive).add_const _

abbrev FirstLevel {d : ℕ} (hd : 0 < d) (routing : Routing d) (external : ExternalArrivals d) :=
  ∀ (address : Address d) (port : Bool),
    Queue (routedArrivals (routing ⟨0, hd⟩ address) port (external address))

def first {d : ℕ} {hd : 0 < d} {routing : Routing d} {external : ExternalArrivals d}
    (queues : FirstLevel hd routing external) : FirstLevelDepartures d :=
  fun address port => output (queues address port)

/-- Converting the first level to the actual chronological LCFS dynamics
delays every butterfly departure. The downstream network uses the same
local-arrival-index routing choices and the same two-stream merges. -/
theorem network_departures_le {d : ℕ} {hd : 0 < d} {routing : Routing d}
    {external : ExternalArrivals d} (queues : FirstLevel hd routing external) (arc : Arc d) :
    ∀ k, fifoDepartures routing external arc k ≤
      firstReplacementDepartures routing external (first queues) arc k := by
  apply fifoDepartures_le_firstReplacement
  intro stage hStage address port k
  have heq : stage = ⟨0, hd⟩ := Fin.ext hStage
  subst stage
  exact fifo_le (queues address port) k

theorem cut_population_le {d : ℕ} {hd : 0 < d} {routing : Routing d}
    {external : ExternalArrivals d} (queues : FirstLevel hd routing external)
    (cut : Fin d) (t : ℝ) :
    cutPopulation external (fifoDepartures routing external) cut t ≤
      cutPopulation external (firstReplacementDepartures routing external (first queues)) cut t := by
  exact cutPopulation_le_of_departures_le external _ _
    (network_departures_le queues) cut t (fifoCutEvents_finite routing external cut t)
end ButterflyQueues.ConcreteLCFSFirstLevel
