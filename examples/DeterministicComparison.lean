import ButterflyQueues.Queueing.DeterministicComparison
open ButterflyQueues

example {arrival : ℕ → ℝ} (trace : UnitServiceTrace arrival)
    (ordered : Monotone arrival) (nonnegative : ∀ n, 0 ≤ arrival n) (n : ℕ) :
    fifoDeparture arrival n ≤ trace.departure n :=
  trace.fifoDeparture_le ordered nonnegative n
