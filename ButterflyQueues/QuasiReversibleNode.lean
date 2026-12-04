module
public import ButterflyQueues.PoissonDeparture
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ButterflyQueues.QuasiReversibleNode
open PoissonDeparture

noncomputable def centered (t : ℝ) (events : Measure ℝ) : Measure ℝ :=
  events.map (fun s => s - t)

theorem measurable_centered (t : ℝ) : Measurable (centered t) :=
  Measure.measurable_map _ (measurable_id.sub_const t)

/-- A stationary queue process, with its full state left abstract. This
interface imposes no PS, FIFO, exponential-service or unit-work assumption. -/
structure Queue (rate : ℝ≥0) where
  State : Type
  [stateMeasurableSpace : MeasurableSpace State]
  Sample : Type
  [sampleMeasurableSpace : MeasurableSpace Sample]
  law : Measure Sample
  [probability : IsProbabilityMeasure law]
  state : ℝ → Sample → State
  measurable_state : ∀ t, Measurable (state t)
  population : State → ℕ
  measurable_population : Measurable population
  arrivals : Sample → Measure ℝ
  departures : Sample → Measure ℝ
  measurable_arrivals : Measurable arrivals
  measurable_departures : Measurable departures
  poisson_input : IsPoisson arrivals rate law
  stationary : ∀ t, IdentDistrib
    (fun ω => (state t ω, centered t (arrivals ω), centered t (departures ω)))
    (fun ω => (state 0 ω, arrivals ω, departures ω)) law law

attribute [instance] Queue.stateMeasurableSpace Queue.sampleMeasurableSpace Queue.probability

/-- The properties consumed by the network analysis. Poisson output is an
explicit certificate, proved from a reversal representation below, rather
than inferred merely from a candidate invariant state distribution. -/
structure CertifiedQueue (rate : ℝ≥0) extends Queue rate where
  future_input : IndepFun (state 0) (future ∘ arrivals) law
  past_output : IndepFun (state 0) (past ∘ departures) law
  poisson_output : IsPoisson departures rate law

variable {rate : ℝ≥0}

noncomputable def certify_from_time_reversal (queue : Queue rate)
    (hCausal : IndepFun (queue.state 0) (future ∘ queue.arrivals) queue.law)
    (reverse : queue.Sample → queue.Sample) (hReverse : MeasurePreserving reverse queue.law queue.law)
    (flip : queue.State → queue.State) (hFlip : Measurable flip) (hInvolution : Function.Involutive flip)
    (hState : (fun ω => queue.state 0 (reverse ω)) =ᵐ[queue.law] fun ω => flip (queue.state 0 ω))
    (hSwap : queue.departures =ᵐ[queue.law] fun ω => reflect (queue.arrivals (reverse ω))) :
    CertifiedQueue rate where
  toQueue := queue
  future_input := hCausal
  past_output := (quasi_reversible_of_time_reversal (queue.measurable_state 0)
    queue.measurable_arrivals hCausal reverse hReverse flip hFlip hInvolution hState hSwap).past_output
  poisson_output := poisson_departures_of_time_reversal queue.poisson_input
    queue.measurable_departures reverse hReverse hSwap

/-- A reversed queue may use a different state space or service discipline.
Self-reversibility is a sufficient special case, not an interface requirement. -/
noncomputable def certify_from_reversed_model (queue : Queue rate)
    (hCausal : IndepFun (queue.state 0) (future ∘ queue.arrivals) queue.law)
    {Ξ T : Type*} [MeasurableSpace Ξ] [MeasurableSpace T]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (reversedState : Ξ → T) (reversedArrivals : Ξ → Measure ℝ)
    (hs : Measurable reversedState) (ha : Measurable reversedArrivals)
    (hReverseInput : IsPoisson reversedArrivals rate ν)
    (hReverseCausal : IndepFun reversedState (future ∘ reversedArrivals) ν)
    (reverse : queue.Sample → Ξ) (hReverse : MeasurePreserving reverse queue.law ν)
    (stateMap : T → queue.State) (hStateMap : Measurable stateMap)
    (hState : (fun ω => stateMap (reversedState (reverse ω))) =ᵐ[queue.law] queue.state 0)
    (hSwap : queue.departures =ᵐ[queue.law] fun ω => reflect (reversedArrivals (reverse ω))) :
    CertifiedQueue rate where
  toQueue := queue
  future_input := hCausal
  past_output := by
    have hIndep := (indep_precomp_preserving hs (measurable_future.comp ha)
      hReverseCausal reverse hReverse).comp hStateMap measurable_reflect
    apply hIndep.congr hState
    filter_upwards [hSwap] with ω hω
    change reflect (future (reversedArrivals (reverse ω))) = past (queue.departures ω)
    rw [hω, past_reflect]
  poisson_output := ((hReverseInput.precomp reverse hReverse).reflected).congr
    queue.measurable_departures hSwap.symm

theorem quasi_reversible_at (queue : CertifiedQueue rate) (t : ℝ) :
    QuasiReversibleAtZero (queue.state t) (centered t ∘ queue.arrivals)
      (centered t ∘ queue.departures) queue.law := by
  constructor
  · have hm : Measurable (fun x : queue.State × Measure ℝ × Measure ℝ => (x.1, future x.2.1)) :=
      measurable_fst.prodMk (measurable_future.comp measurable_snd.fst)
    exact indepFun_of_identDistrib_pair queue.future_input ((queue.stationary t).comp hm).symm
  · have hm : Measurable (fun x : queue.State × Measure ℝ × Measure ℝ => (x.1, past x.2.2)) :=
      measurable_fst.prodMk (measurable_past.comp measurable_snd.snd)
    exact indepFun_of_identDistrib_pair queue.past_output ((queue.stationary t).comp hm).symm

theorem poisson_departures (queue : CertifiedQueue rate) :
    IsPoisson queue.departures rate queue.law := queue.poisson_output

/-- Expected population is supplied separately from quasi-reversibility,
so the generic network theorem can use different disciplines and bounds. -/
structure MeanBound (queue : Queue rate) (bound : ℝ) : Prop where
  integrable : Integrable (fun ω => (queue.population (queue.state 0 ω) : ℝ)) queue.law
  bound : (∫ ω, (queue.population (queue.state 0 ω) : ℝ) ∂queue.law) ≤ bound

theorem MeanBound.at_time {queue : Queue rate} {bound : ℝ} (h : MeanBound queue bound) (t : ℝ) :
    Integrable (fun ω => (queue.population (queue.state t ω) : ℝ)) queue.law ∧
      (∫ ω, (queue.population (queue.state t ω) : ℝ) ∂queue.law) ≤ bound := by
  have hm : Measurable (fun x : queue.State × Measure ℝ × Measure ℝ => (queue.population x.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (queue.measurable_population.comp measurable_fst)
  have hIdent := (queue.stationary t).comp hm
  exact ⟨hIdent.integrable_iff.mpr h.integrable, hIdent.integral_eq.trans_le h.bound⟩

end ButterflyQueues.QuasiReversibleNode
