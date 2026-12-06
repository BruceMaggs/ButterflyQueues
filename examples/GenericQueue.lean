import ButterflyQueues.Queueing.QuasiReversibility
open ButterflyQueues
open scoped NNReal

-- This example depends on the abstract interface, not a concrete discipline.
example {rate : NNReal} (q : QuasiReversibleNode.CertifiedQueue rate) :
    PoissonDeparture.IsPoisson q.departures rate q.law :=
  QuasiReversibleNode.poisson_departures q

#check QuasiReversibleNode.certify_from_time_reversal
#check QuasiReversibleNode.certify_from_reversed_model
#check QuasiReversibleNode.MeanBound.at_time
