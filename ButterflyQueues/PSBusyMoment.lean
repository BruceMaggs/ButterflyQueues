module
public import ButterflyQueues.PSBusyTrace
public import ButterflyQueues.PSBusyCount
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSBusyMoment
open PSBusyTrace

theorem count_law {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (law rate).map Prod.fst = (EquilibriumExponential.gapProcessLaw rate).map PSBusyCount.count := by
  apply Measure.ext_of_singleton
  intro k
  rw [count_law_sum, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.map_apply PSBusyCount.measurable_count (measurableSet_singleton _)]
  cases k with
  | zero =>
      have hn : ∀ g, PSBusyCount.count g ≠ 0 := fun g => (LCFSSourcePaths.busyCount_positive _ _).ne'
      have he : PSBusyCount.count ⁻¹' {0} = ∅ := by ext g; simp [hn g]
      rw [he, measure_empty]
      simp
  | succ m =>
      have hsum : (∑' n, (PSPoissonBusyInput.virtualInputLaw n rate Set.univ • Measure.dirac (n + 1)) {m + 1}) =
          PSPoissonBusyInput.virtualInputLaw m rate Set.univ := by
        rw [tsum_eq_single m]
        · simp
        · intro n hn
          have hne : n + 1 ≠ m + 1 := fun h => hn (Nat.add_right_cancel h)
          simp [hne, hn]
      rw [hsum, PSBusyTermination.virtual_input_mass m rate hr, PSBusyCount.event_mass hr hRate m]
      rfl

theorem count_integrable {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable (fun value : Trace => (value.1 : ℝ)) (law rate) := by
  have hCast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have hSource : Integrable (fun n : ℕ => (n : ℝ))
      ((EquilibriumExponential.gapProcessLaw rate).map PSBusyCount.count) :=
    (integrable_map_measure hCast.aestronglyMeasurable PSBusyCount.measurable_count.aemeasurable).2
      (LCFSArrivalMean.lifetime_integrable hr hRate)
  rw [← count_law hr hRate] at hSource
  exact (integrable_map_measure hCast.aestronglyMeasurable measurable_fst.aemeasurable).1 hSource

theorem count_mean {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ value : Trace, (value.1 : ℝ) ∂law rate) = 1 / (1 - (rate : ℝ)) := by
  have hCast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  calc
    _ = ∫ n : ℕ, (n : ℝ) ∂(law rate).map Prod.fst :=
      (integral_map measurable_fst.aemeasurable hCast.aestronglyMeasurable).symm
    _ = ∫ n : ℕ, (n : ℝ) ∂(EquilibriumExponential.gapProcessLaw rate).map PSBusyCount.count := by
      rw [count_law hr hRate]
    _ = ∫ g, (PSBusyCount.count g : ℝ) ∂EquilibriumExponential.gapProcessLaw rate :=
      integral_map PSBusyCount.measurable_count.aemeasurable hCast.aestronglyMeasurable
    _ = _ := LCFSArrivalMean.lifetime_mean hr hRate
end ButterflyQueues.PSBusyMoment