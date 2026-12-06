module
public import ButterflyQueues.PSStationaryReversal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSQuasiReversibility
open QuasiReversibleNode

/-- A concrete stationary single-class processor-sharing queue with deterministic
unit-work jobs and positive stable Poisson input. Its state contains every
remaining service requirement, rather than just the population. -/
def certified (rate : NNReal) (hr : 0 < rate) (hRate : (rate : ℝ) < 1) : CertifiedQueue rate :=
  certify_from_time_reversal (PSJointQueue.queue rate hr hRate)
    (PSJointQueue.path_future_input hr hRate) LCFSCycles.reversePath
    (PSCycles.pathLaw_reverse_preserving hr hRate) PSRegularTrace.flip
    PSFiniteReconstruction.measurable_flip PSRegularTrace.flip_involutive
    (PSStationaryReversal.state_reversed hr hRate) (Eventually.of_forall LCFSCycles.reverse_swaps)

/-- The full causal PS residual state is independent of all past departures. -/
theorem past_output {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IndepFun (PSJointQueue.pathState 0) (PoissonDeparture.past ∘ LCFSCycles.departureProcess)
      (PSCycles.pathLaw rate) := (certified rate hr hRate).past_output

/-- Quasi-reversibility at an arbitrary stationary observation time. -/
theorem quasi_reversible_at {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (t : ℝ) :
    PoissonDeparture.QuasiReversibleAtZero (PSJointQueue.pathState t)
      (centered t ∘ LCFSCycles.arrivalProcess) (centered t ∘ LCFSCycles.departureProcess)
      (PSCycles.pathLaw rate) := QuasiReversibleNode.quasi_reversible_at (certified rate hr hRate) t

/-- The entire stationary departure point process has the input Poisson rate,
including the joint laws of counts on disjoint bounded measurable sets. -/
theorem poisson_departures {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson LCFSCycles.departureProcess rate (PSCycles.pathLaw rate) :=
  (certified rate hr hRate).poisson_output

theorem empty_isPoisson : PoissonDeparture.IsPoisson (fun _ : Unit => (0 : Measure ℝ)) 0 (Measure.dirac ()) := by
  have hp : MeasurePreserving (fun _ : Unit => (0 : Measure ℝ)) (Measure.dirac ()) (EquilibriumExponential.sourceLaw 0) := by
    refine ⟨measurable_const, ?_⟩
    simp [Measure.map_dirac' measurable_const, EquilibriumExponential.sourceLaw]
  exact (SourcePoissonProcess.isPoisson 0).precomp _ hp

/-- The zero-input PS queue remains empty. This supplies its probability law
explicitly, without using the positive-rate length-biased cycle construction. -/
def zeroQueue : Queue 0 where
  State := PSServiceDynamics.State
  Sample := Unit
  law := Measure.dirac ()
  state := fun _ _ => []
  measurable_state := fun _ => measurable_const
  population := List.length
  measurable_population := FiniteListSpace.measurable_length
  arrivals := fun _ => 0
  departures := fun _ => 0
  measurable_arrivals := measurable_const
  measurable_departures := measurable_const
  poisson_input := empty_isPoisson
  stationary := by
    intro t
    simpa only [centered, Measure.map_zero] using
      (IdentDistrib.refl (μ := Measure.dirac ())
        (show AEMeasurable (fun _ : Unit => (([] : PSServiceDynamics.State), (0 : Measure ℝ), (0 : Measure ℝ))) (Measure.dirac ())
          from measurable_const.aemeasurable))

def certifiedZero : CertifiedQueue 0 where
  toQueue := zeroQueue
  future_input := indepFun_const_left [] _
  past_output := indepFun_const_left [] _
  poisson_output := empty_isPoisson

/-- A certified PS queue for every nonnegative stable Poisson rate. -/
def certifiedStable (rate : NNReal) (hRate : (rate : ℝ) < 1) : CertifiedQueue rate := by
  classical
  by_cases h : rate = 0
  · subst rate; exact certifiedZero
  · exact certified rate (pos_iff_ne_zero.mpr h) hRate

theorem stable_quasi_reversible_at (rate : NNReal) (hRate : (rate : ℝ) < 1) (t : ℝ) :
    let queue := certifiedStable rate hRate
    PoissonDeparture.QuasiReversibleAtZero (queue.state t) (centered t ∘ queue.arrivals)
      (centered t ∘ queue.departures) queue.law :=
  QuasiReversibleNode.quasi_reversible_at (certifiedStable rate hRate) t

theorem stable_poisson_departures (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    let queue := certifiedStable rate hRate
    PoissonDeparture.IsPoisson queue.departures rate queue.law :=
  (certifiedStable rate hRate).poisson_output
end ButterflyQueues.PSQuasiReversibility