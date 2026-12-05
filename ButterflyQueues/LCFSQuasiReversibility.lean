module
public import ButterflyQueues.LCFSStationaryReconstruction
public import ButterflyQueues.EventualIndependence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSQuasiReversibility
open ConcreteLCFSNode LCFSSourcePaths QuasiReversibleNode

/-- The entire stationary residual stack is independent of the complete
past departure process under the actual Poisson-source queue law. -/
theorem past_output {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IndepFun (state 0) (PoissonDeparture.past ∘ departures) (jointLaw rate) := by
  have := jointLaw_probability hr
  apply EventualIndependence.of_eventually_equal (jointLaw rate)
    LCFSStationaryReconstruction.measurable_reconstruct (measurable_state 0)
    (PoissonDeparture.measurable_past.comp measurable_departures)
  · intro n
    exact LCFSFiniteReconstruction.reconstruction_past_independent hr hRate (n : ℝ≥0)
  · exact LCFSStationaryReconstruction.joint_reconstruction hr hRate

/-- The concrete source-driven stationary unit-work LCFS-PR queue is
quasi-reversible at every strictly positive stable Poisson arrival rate.
The state is its full residual stack, not merely its population. -/
def certified (rate : ℝ≥0) (hr : 0 < rate) (hRate : (rate : ℝ) < 1) : CertifiedQueue rate where
  toQueue := ConcreteLCFSNode.queue rate hr
  future_input := ConcreteLCFSNode.future_input hr
  past_output := past_output hr hRate
  poisson_output := ConcreteLCFSNode.poisson_output hr hRate

theorem quasi_reversible_at {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (t : ℝ) :
    PoissonDeparture.QuasiReversibleAtZero (state t) (centered t ∘ arrivals) (centered t ∘ departures) (jointLaw rate) :=
  QuasiReversibleNode.quasi_reversible_at (certified rate hr hRate) t

theorem poisson_departures {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson departures rate (jointLaw rate) :=
  (certified rate hr hRate).poisson_output

/-- The zero-rate Poisson source and the empty queue form a genuine
probability model. The positive-rate cycle law is not used at rate zero. -/
theorem empty_isPoisson : PoissonDeparture.IsPoisson (fun _ : Unit => (0 : Measure ℝ)) 0 (Measure.dirac ()) := by
  have hp : MeasurePreserving (fun _ : Unit => (0 : Measure ℝ)) (Measure.dirac ()) (EquilibriumExponential.sourceLaw 0) := by
    refine ⟨measurable_const, ?_⟩
    simp [Measure.map_dirac' measurable_const, EquilibriumExponential.sourceLaw]
  exact (SourcePoissonProcess.isPoisson 0).precomp _ hp

def zeroQueue : Queue 0 where
  State := LCFSResidualStack.State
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
        (show AEMeasurable (fun _ : Unit => (([] : LCFSResidualStack.State), (0 : Measure ℝ), (0 : Measure ℝ))) (Measure.dirac ())
          from measurable_const.aemeasurable))

def certifiedZero : CertifiedQueue 0 where
  toQueue := zeroQueue
  future_input := indepFun_const_left [] _
  past_output := indepFun_const_left [] _
  poisson_output := empty_isPoisson

/-- A certified unit-work LCFS-PR queue at every nonnegative stable
Poisson rate, with the empty process supplied explicitly at rate zero. -/
def certifiedStable (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) : CertifiedQueue rate := by
  classical
  by_cases h : rate = 0
  · subst rate; exact certifiedZero
  · exact certified rate (pos_iff_ne_zero.mpr h) hRate

theorem stable_quasi_reversible_at (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) (t : ℝ) :
    let queue := certifiedStable rate hRate
    PoissonDeparture.QuasiReversibleAtZero (queue.state t) (centered t ∘ queue.arrivals)
      (centered t ∘ queue.departures) queue.law :=
  QuasiReversibleNode.quasi_reversible_at (certifiedStable rate hRate) t
end ButterflyQueues.LCFSQuasiReversibility
