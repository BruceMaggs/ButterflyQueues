module
public import ButterflyQueues.PSPopulationMean
public import ButterflyQueues.FifoLCFSPopulation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.FifoPSPopulation
open BilateralRenewal PSStationaryState
open FifoLCFSPopulation (population departure_spacing)

/-- FIFO finishes all work present at time t within the number of jobs
in the PS queue, since both queues have the same unit-input workload. -/
theorem departure_le_time_add_length {gaps : Gaps}
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps)) {t : ℝ} {i : ℤ}
    (hi : Bracket gaps t i) :
    TwoSidedFifo.departure (anchor gaps) i ≤ t + (current gaps t).length := by
  have hw := current_workload hStable hi
  have hl := UnitResidualWork.work_le_length (current gaps t) (current_unit_bound gaps t)
  change ((current gaps t).sum : ℝ) ≤ _ at hl
  have hm := le_max_right (0 : ℝ)
    (TwoSidedFifo.waiting (anchor gaps) i + 1 - (t - anchor gaps i))
  rw [← hw] at hm
  unfold TwoSidedFifo.departure
  linarith

/-- On a common two-sided unit-work arrival path, physical FIFO
occupation never exceeds physical PS occupation. This compares
counts, without matching arrival identities to completion ranks. -/
theorem population_le_ps {gaps : Gaps}
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps)) {t : ℝ} {i : ℤ}
    (hi : Bracket gaps t i) :
    population (anchor gaps) t ≤ ((current gaps t).length : ℝ≥0∞) := by
  classical
  let N := (current gaps t).length
  let S : Finset ℤ := (Finset.range N).image (fun n : ℕ => i - (n : ℤ))
  have hSupport : ∀ j, j ∉ S →
      (if anchor gaps j ≤ t ∧ t < TwoSidedFifo.departure (anchor gaps) j
        then (1 : ℝ≥0∞) else 0) = 0 := by
    intro j hj
    split_ifs with hp
    · have hji : j ≤ i := by
        by_contra hn
        have ha := anchor_monotone gaps (show i + 1 ≤ j by omega)
        exact (not_lt_of_ge (ha.trans hp.1)) hi.2
      let n := (i - j).toNat
      have hn : (n : ℤ) = i - j := Int.toNat_of_nonneg (by omega)
      have hNot : N ≤ n := by
        by_contra h
        apply hj
        exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), by omega⟩
      have hd := departure_spacing (anchor gaps) hStable i n
      rw [show i - (n : ℤ) = j by omega] at hd
      have hb := departure_le_time_add_length hStable hi
      have hc : (N : ℝ) ≤ n := by exact_mod_cast hNot
      have : ¬t < TwoSidedFifo.departure (anchor gaps) j := by
        dsimp only [N] at hc
        linarith
      exact False.elim (this hp.2)
    · rfl
  unfold population
  rw [tsum_eq_sum hSupport]
  calc
    _ ≤ ∑ _j ∈ S, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs <;> simp
    _ = (S.card : ℝ≥0∞) := by simp
    _ = (N : ℝ≥0∞) := by
      congr 1
      rw [Finset.card_image_of_injective _ (by intro a b h; dsimp only at h; omega), Finset.card_range]

/-- Exact stationary mean on the original source probability space. -/
theorem sampling_population_mean {rate : NNReal} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    (∫⁻ pair, ((current pair.1 pair.2).length : ENNReal)
      ∂PoissonOriginCalibration.samplingLaw rate) =
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  let f : Measure ℝ → ENNReal := fun μ => (PSJointQueue.stateFromInput 0 μ).length
  have hf : Measurable f := (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
    (FiniteListSpace.measurable_length.comp (PSJointQueue.measurable_stateFromInput 0))
  have hSource : (∫⁻ μ, f μ ∂EquilibriumExponential.sourceLaw rate) =
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) :=
    ((PSCycleInput.arrivals_law hr hRate).lintegral_comp hf).symm.trans
      (PSPopulationMean.population_lintegral hr hRate)
  have hp : MeasurePreserving BilateralRenewal.state
      (PoissonOriginCalibration.samplingLaw rate) (EquilibriumExponential.sourceLaw rate) :=
    ⟨BilateralRenewal.measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  calc
    _ = ∫⁻ pair, f (BilateralRenewal.state pair) ∂PoissonOriginCalibration.samplingLaw rate := by
      apply lintegral_congr_ae
      filter_upwards [PoissonSourceDecoder.decode_state_ae hr] with pair he
      simp only [f, PSJointQueue.stateFromInput, he, add_zero]
    _ = _ := (hp.lintegral_comp hf).trans hSource

/-- Pathwise FIFO/PS comparison for the same two-sided arrivals. -/
theorem sampling_population_le {rate : NNReal} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      population (anchor pair.1) pair.2 ≤ ((current pair.1 pair.2).length : ENNReal) := by
  filter_upwards [LCFSStationaryStack.ae_sampling_stable hr hRate,
    LCFSStationaryStack.ae_finite_past_representation hr hRate] with pair hs hb
  obtain ⟨i, hi, _⟩ := hb 0
  simp only [add_zero] at hi
  exact population_le_ps hs hi

/-- The stationary FIFO mean bound obtained from the actual PS queue. -/
theorem sampling_mean_bound {rate : NNReal} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    (∫⁻ pair, population (anchor pair.1) pair.2 ∂PoissonOriginCalibration.samplingLaw rate) ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) :=
  (lintegral_mono_ae (sampling_population_le hr hRate)).trans_eq
    (sampling_population_mean hr hRate)
end ButterflyQueues.FifoPSPopulation


