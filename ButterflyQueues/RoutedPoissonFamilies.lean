module
public import ButterflyQueues.RoutedPoissonWindows
public import ButterflyQueues.DisjointMarkedColours
public import ButterflyQueues.PoissonWindowFamily
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.RoutedPoissonFamilies
open BilateralRenewal
variable {k : ℕ}

def realCounts (a : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (pair : StationaryFirstLevel.Sample × ℝ) (index : Fin k × Bool) : ℝ :=
  RoutedPoissonWindows.realCounts (a index.1) (T index.1) pair index.2

theorem measurable_realCounts (a : Fin k → ℝ) (T : Fin k → ℝ≥0) : Measurable (realCounts a T) :=
  measurable_pi_iff.mpr (fun index => (measurable_pi_apply index.2).comp
    (RoutedPoissonWindows.measurable_realCounts (a index.1) (T index.1)))

/-- All routed counts across both ports and any finite family of
disjoint half-open time windows have their exact joint independent
Poisson law on the original stationary source and routing sample. -/
theorem joint_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (a : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (hDisj : Pairwise (fun i j => Disjoint (Set.Ioc (a i) (a i + T i)) (Set.Ioc (a j) (a j + T j)))) :
    (FirstLevelDepartureStreams.samplingLaw rate p).map (realCounts a T) =
      Measure.pi (fun index : Fin k × Bool => (poissonMeasure
        (PoissonColourCounts.colourRate (rate * T index.1) (bernoulliMeasure true false p) index.2)).map
          (fun n : ℕ => (n : ℝ))) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hLaw := DisjointMarkedColours.joint_law (bernoulliMeasure true false p)
    (PoissonWindowFamily.selection a T) (PoissonWindowFamily.measurable_selection a T)
    (PoissonWindowFamily.selections_disjoint a T hDisj) (fun j => rate * T j)
    (fun j => (measurable_of_countable (fun S : Finset ℤ => S.card)).comp
      (PoissonWindowFamily.measurable_selection a T j))
    (PoissonWindowFamily.counts_independent hr a T hDisj) (PoissonWindowFamily.count_law hr a T)
  rw [← (SourceRoutingFactorization.packPhase_preserving hr p).map_eq,
    Measure.map_map (measurable_realCounts a T)
      (show Measurable SourceRoutingFactorization.packPhase from
        SourceRoutingFactorization.packPhaseEquiv.measurable)]
  calc
    _ = _ := ?_
    _ = _ := hLaw
  apply Measure.map_congr
  have hAll : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ j : Fin k,
      Set.Finite {i | anchor pair.1 i - pair.2 ∈ Set.Ioc (a j) (a j + T j)} :=
    ae_all_iff.mpr (fun j => FiniteArrivalSelection.ae_window_finite hr (a j) (a j + T j))
  have hFinite := (Measure.quasiMeasurePreserving_fst
    (μ := PoissonOriginCalibration.samplingLaw rate)
    (ν := QueueInput.inputLaw (bernoulliMeasure true false p))).ae hAll
  filter_upwards [hFinite] with pair hp
  funext index
  exact RoutedPoissonWindows.split_count index.2 pair _ measurableSet_Ioc (hp index.1)

theorem rate_eq (rate : ℝ≥0) (p : unitInterval) (T : ℝ≥0) (port : Bool) :
    (PoissonColourCounts.colourRate (rate * T) (bernoulliMeasure true false p) port : ℝ) =
      ((rate : ℝ) * QueueInput.portProbability p port) * T := by
  rw [PoissonColourCounts.routing_rate]
  push_cast
  ring
end ButterflyQueues.RoutedPoissonFamilies
