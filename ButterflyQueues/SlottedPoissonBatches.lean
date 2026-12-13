module
public import ButterflyQueues.SlottedTime
public import ButterflyQueues.SourcePoissonIntervals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedPoissonBatches
open SlottedTime

def duration (c : Clock) : NNReal := ⟨c.width, c.width_pos.le⟩
def grid (c : Clock) (origin : ℝ) (n : ℕ) : ℝ := origin + n * c.width

def batch (c : Clock) (origin : ℝ) (n : ℕ) (events : Measure ℝ) : ENNReal :=
  events (Set.Ioc (grid c origin n) (grid c origin (n + 1)))

 theorem grid_mono (c : Clock) (origin : ℝ) : Monotone (grid c origin) := by
  intro i j hij
  unfold grid
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) c.width_pos.le)

 theorem grid_succ (c : Clock) (origin : ℝ) (n : ℕ) :
    grid c origin (n + 1) = grid c origin n + duration c := by
  change origin + ((n + 1 : ℕ) : ℝ) * c.width = origin + (n : ℝ) * c.width + c.width
  push_cast
  ring

/-- The batches really have the Poisson(rate * slot-width) law on the
existing concrete continuous-time source, rather than an assumed batch law. -/
theorem batch_law (c : Clock) {rate : NNReal} (hr : 0 < rate) (origin : ℝ) (n : ℕ) :
    HasLaw (batch c origin n)
      ((poissonMeasure (rate * duration c)).map (fun n : ℕ => (n : ENNReal)))
      (EquilibriumExponential.sourceLaw rate) := by
  unfold batch
  rw [grid_succ]
  exact
    SourceIntervalPoisson.measure_count_law hr (grid c origin n) (duration c)

/-- Mutual independence of all successive batch counts, not just pairwise
independence. The argument uses the proved Poisson independent increments. -/
theorem batches_independent (c : Clock) {rate : NNReal} (hr : 0 < rate) (origin : ℝ) :
    iIndepFun (batch c origin) (EquilibriumExponential.sourceLaw rate) :=
  SourcePoissonIntervals.counts_independent hr (grid c origin) (grid_mono c origin)

 theorem batch_mean (c : Clock) {rate : NNReal} (hr : 0 < rate) (origin : ℝ) (n : ℕ) :
    (∫⁻ events, batch c origin n events ∂EquilibriumExponential.sourceLaw rate) =
      (rate * duration c : ENNReal) := by
  unfold batch
  rw [grid_succ]
  exact
    SourcePoissonIntervals.interval_count_mean hr (grid c origin n) (duration c)

end ButterflyQueues.SlottedPoissonBatches

