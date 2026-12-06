module
public import ButterflyQueues.BilateralSelectedStream
public import ButterflyQueues.RatedButterfly
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped NNReal Topology
noncomputable section
namespace ButterflyQueues.BypassRatedButterfly
open Butterfly RatedButterfly
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem diagonal_load (hr : 0 < rate) (hLoad : (rate : ℝ) * p < 1) :
    QueueInput.portProbability p true < (rate : ℝ)⁻¹ := by
  simp only [QueueInput.portProbability, ite_true]
  rw [← one_div]
  apply (lt_div_iff₀ (show 0 < (rate : ℝ) from hr)).mpr
  nlinarith

/-- Only the diagonal FIFO workload requires negative backward drift. -/
theorem stage_backward_drift (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (output : Outputs d rate p) (stage : Fin d)
    (marks : Address d → ℤ → Bool) (hMarks : ∀ address, GoodMarks (marks address) p)
    (address : Address d) :
    RoutedFifo.Stable (incoming hr hp hp' output stage address).time (marks address) true :=
  RoutedFifo.stable_of_average _ _ _ _ _ (diagonal_load hr hLoad)
    (incoming hr hp hp' output stage address).past_average ((hMarks address).1 true)

def step (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (output : Outputs d rate p) (stage : Fin d)
    (marks : Address d → ℤ → Bool) (hMarks : ∀ address, GoodMarks (marks address) p) :
    Outputs d rate p := by
  intro address port
  let arrivals := incoming hr hp hp' output stage address
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  have hRec : BilateralSelection.Recurs (marks address) port :=
    ⟨routing_infinite_of_density _ _ hPositive ((hMarks address).2.1 port),
      routing_infinite_of_density _ _ hPositive ((hMarks address).2.2 port)⟩
  cases port
  · exact ⟨BilateralSelection.selectedStream arrivals.toStream (marks address) false hRec,
      BilateralSelection.selected_past_average arrivals.toStream (marks address) false
        _ _ hPositive arrivals.past_average hRec ((hMarks address).2.2 false)⟩
  · refine ⟨RoutedFifo.departureStream arrivals.time (marks address) true
      (rate : ℝ)⁻¹ (QueueInput.portProbability p true) hPositive (diagonal_load hr hLoad)
      arrivals.past_average ((hMarks address).1 true) hRec ((hMarks address).2.2 true)
      (future_of_stream arrivals.toStream), ?_⟩
    exact RoutedFifo.selectedDeparture_past_average _ _ _ _ _ hPositive (diagonal_load hr hLoad)
      arrivals.past_average ((hMarks address).1 true) hRec ((hMarks address).2.2 true)

def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (marks : Fin d → Address d → ℤ → Bool)
    (hMarks : ∀ stage address, GoodMarks (marks stage address) p) :
    List (Fin d) → Outputs d rate p → Outputs d rate p
  | [], output => output
  | stage :: stages, output => iterate hr hp hp' hLoad marks hMarks stages
      (step hr hp hp' hLoad output stage (marks stage) (hMarks stage))

theorem every_level_backward_drift (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (marks : Fin d → Address d → ℤ → Bool)
    (hMarks : ∀ stage address, GoodMarks (marks stage address) p)
    (initial : Outputs d rate p) (stages : List (Fin d)) (stage : Fin d) (address : Address d) :
    RoutedFifo.Stable (incoming hr hp hp'
      (iterate hr hp hp' hLoad marks hMarks stages initial) stage address).time (marks stage address) true :=
  stage_backward_drift hr hp hp' hLoad _ stage (marks stage) (hMarks stage) address

end ButterflyQueues.BypassRatedButterfly
