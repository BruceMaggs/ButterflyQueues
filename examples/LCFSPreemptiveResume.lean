import ButterflyQueues.Queueing.LCFSPreemptiveResume
open ButterflyQueues
open scoped NNReal
noncomputable section

example (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.CertifiedQueue rate :=
  LCFSQuasiReversibility.certifiedStable rate hRate

example (rate : NNReal) (hRate : (rate : ℝ) < 1) :
    QuasiReversibleNode.MeanBound
      (LCFSQuasiReversibility.certifiedStable rate hRate).toQueue
      ((rate : ℝ) / (1 - (rate : ℝ))) :=
  LCFSPopulationMean.meanBoundStable rate hRate
