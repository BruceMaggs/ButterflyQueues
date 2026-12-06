module
public import ButterflyQueues.PSCycleInput
public import ButterflyQueues.PSFiniteReconstruction
public import ButterflyQueues.ExponentialSourceReversal
public import ButterflyQueues.ExponentialIndependentIncrements
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSReverseInput

theorem departures_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving LCFSCycles.departureProcess (PSCycles.pathLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
  have h := (ExponentialSourceReversal.source_reflection_preserving rate).comp
    ((PSCycleInput.arrivals_law hr hRate).comp (PSCycles.pathLaw_reverse_preserving hr hRate))
  have he : PoissonDeparture.reflect ∘ LCFSCycles.arrivalProcess ∘ LCFSCycles.reversePath =
      LCFSCycles.departureProcess := funext (fun p => (LCFSCycles.reverse_swaps p).symm)
  rwa [he] at h

theorem window_future (T : NNReal) (μ : Measure ℝ) :
    PSFiniteReconstruction.windowState T (PoissonDeparture.future μ) =
      PSFiniteReconstruction.windowState T μ := by
  have hSub : Set.Ioc 0 (T : ℝ) ⊆ Set.Ioi 0 := fun _ hx => hx.1
  unfold PSFiniteReconstruction.windowState LCFSFiniteReconstruction.windowInput PoissonDeparture.future
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hSub]

theorem reconstruction_past_independent {rate : NNReal} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (T : NNReal) :
    IndepFun (fun path => PSFiniteReconstruction.windowState T (LCFSCycles.departureProcess path))
      (fun path => PoissonDeparture.past (LCFSCycles.departureProcess path)) (PSCycles.pathLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have := PSCycles.pathLaw_probability hr hRate
  have hInd := PoissonDeparture.indep_precomp_preserving PoissonDeparture.measurable_past
    PoissonDeparture.measurable_future (ExponentialIndependentIncrements.source_past_future_independent hr)
    LCFSCycles.departureProcess (departures_law hr hRate)
  have h := hInd.symm.comp (PSFiniteReconstruction.measurable_windowState T) measurable_id
  apply h.congr
  · exact Eventually.of_forall (fun path => window_future T (LCFSCycles.departureProcess path))
  · exact Eventually.of_forall (fun _ => rfl)
end ButterflyQueues.PSReverseInput