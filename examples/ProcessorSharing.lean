import ButterflyQueues.Queueing.ProcessorSharing
open MeasureTheory
open ButterflyQueues
open scoped NNReal
noncomputable section

-- Package the concrete queue, including its zero-rate branch.
example (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.CertifiedQueue rate :=
  PSQuasiReversibility.certifiedStable rate hRate

example (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    let q := PSQuasiReversibility.certifiedStable rate hRate
    PoissonDeparture.IsPoisson q.departures rate q.law :=
  PSQuasiReversibility.stable_poisson_departures rate hRate

-- The reusable bound includes integrability; it is distinct from exact equality.
example (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.MeanBound
      (PSQuasiReversibility.certifiedStable rate hRate).toQueue
      ((rate : ℝ) / (1 - (rate : ℝ))) :=
  PSPopulationMean.meanBoundStable rate hRate

example {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ path, PSPopulationMean.population path ∂PSCycles.pathLaw rate) =
      (rate : ℝ) / (1 - (rate : ℝ)) :=
  PSPopulationMean.population_mean hr hRate
