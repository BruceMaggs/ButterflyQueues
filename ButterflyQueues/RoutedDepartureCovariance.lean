module
public import ButterflyQueues.SelectionRelabel
public import ButterflyQueues.RatedButterfly

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter ProbabilityTheory

namespace ButterflyQueues.RoutedFifo

theorem increment_relabel_translate (arrival : ℤ → ℝ) (marks : ℤ → Bool)
    (port : Bool) (k : ℤ) (h : ℝ) :
    increment (fun i => arrival (i + k) + h) (StationaryRouting.shift marks k) port =
      fun i => increment arrival marks port (i + k) := by
  funext i
  unfold increment work StationaryRouting.shift
  change QueueInput.routedWork port (marks (i + k)) -
    ((arrival (i + 1 + k) + h) - (arrival (i + k) + h)) =
      QueueInput.routedWork port (marks (i + k)) - (arrival (i + k + 1) - arrival (i + k))
  rw [show i + 1 + k = i + k + 1 by omega]
  ring

theorem departure_relabel_translate (arrival : ℤ → ℝ) (marks : ℤ → Bool)
    (port : Bool) (k : ℤ) (h : ℝ) (i : ℤ) :
    departure (fun j => arrival (j + k) + h) (StationaryRouting.shift marks k) port i =
      departure arrival marks port (i + k) + h := by
  unfold departure waiting
  rw [increment_relabel_translate, Loynes.backwardWorkload_shift]
  ring

/-- Covariance of actual selected departure times, with a measurable
arrival-dependent relabeling of each output port. -/
theorem selectedDeparture_relabel_translate (arrival : ℤ → ℝ) (marks : ℤ → Bool)
    (port : Bool) (k : ℤ) (h : ℝ) (hRec : BilateralSelection.Recurs marks port) (i : ℤ) :
    selectedDeparture (fun j => arrival (j + k) + h) (StationaryRouting.shift marks k) port i =
      selectedDeparture arrival marks port
        (i + BilateralSelection.relabelOffset marks port k) + h := by
  unfold selectedDeparture
  rw [departure_relabel_translate,
    BilateralSelection.index_shift marks port k hRec
      (BilateralSelection.recurs_shift marks port k hRec)]

end ButterflyQueues.RoutedFifo

namespace ButterflyQueues.StationaryButterflyStep
open Butterfly
variable {dimension : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def outputOffset (input : Input dimension Ω μ) (stage : Fin dimension)
    (h : ℝ) (pair : Sample dimension Ω) (address : Address dimension) (port : Bool) : ℤ :=
  BilateralSelection.relabelOffset (pair.2 address) port (offset input stage h pair.1 address)

theorem measurable_outputOffset (input : Input dimension Ω μ) (stage : Fin dimension)
    (h : ℝ) (address : Address dimension) (port : Bool) :
    Measurable (fun pair => outputOffset input stage h pair address port) :=
  BilateralSelection.measurable_relabelOffset _ (fun i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply address).comp measurable_snd)) port _
      ((measurable_offset input stage h address).comp measurable_fst)

theorem indexedOutput_covariance (input : Input dimension Ω μ) (stage : Fin dimension)
    (pair : Sample dimension Ω) (h : ℝ) (address : Address dimension) (port : Bool)
    (hRec : BilateralSelection.Recurs (pair.2 address) port) (i : ℤ) :
    indexedOutput input stage (timeShift input stage h pair) address port i =
      indexedOutput input stage pair address port
        (i + outputOffset input stage h pair address port) + h := by
  have hArrival : (merged input stage (input.timeShift h pair.1) address).time =
      fun j => (merged input stage pair.1 address).time
        (j + offset input stage h pair.1 address) + h :=
    funext (merged_covariance input stage h pair.1 address)
  change RoutedFifo.selectedDeparture
    (merged input stage (input.timeShift h pair.1) address).time
    (StationaryRouting.shift (pair.2 address) (offset input stage h pair.1 address)) port i = _
  rw [hArrival]
  exact RoutedFifo.selectedDeparture_relabel_translate _ _ _ _ _ hRec i

theorem ae_indexedOutput_covariance [IsProbabilityMeasure μ]
    (input : Input dimension Ω μ) (stage : Fin dimension) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᵐ pair ∂sampleLaw p μ, ∀ h : ℝ, ∀ address : Address dimension,
      ∀ port : Bool, ∀ i : ℤ,
        indexedOutput input stage (timeShift input stage h pair) address port i =
          indexedOutput input stage pair address port
            (i + outputOffset input stage h pair address port) + h := by
  have hMarks := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address dimension) p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address dimension) p)
  filter_upwards [hMarks] with pair hPair
  intro h address port i
  have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
  have hRec : BilateralSelection.Recurs (pair.2 address) port :=
    ⟨routing_infinite_of_density _ _ hPositive ((hPair address).2.1 port),
      routing_infinite_of_density _ _ hPositive ((hPair address).2.2 port)⟩
  exact indexedOutput_covariance input stage pair h address port hRec i

end ButterflyQueues.StationaryButterflyStep
