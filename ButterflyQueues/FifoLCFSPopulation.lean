module
public import ButterflyQueues.LCFSPopulationMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.FifoLCFSPopulation
open BilateralRenewal LCFSStationaryStack

/-- Physical FIFO packet occupation, with the packet in service included. -/
def population (arrival : ℤ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑' j : ℤ, if arrival j ≤ t ∧ t < TwoSidedFifo.departure arrival j then 1 else 0

theorem departure_spacing (arrival : ℤ → ℝ)
    (hStable : TwoSidedFifo.BackwardStable arrival) (i : ℤ) (n : ℕ) :
    TwoSidedFifo.departure arrival (i - (n : ℤ)) + (n : ℝ) ≤
      TwoSidedFifo.departure arrival i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := TwoSidedFifo.departure_succ_ge arrival hStable (i - ((n + 1 : ℕ) : ℤ))
    rw [show i - ((n + 1 : ℕ) : ℤ) + 1 = i - (n : ℤ) by omega] at h
    push_cast at h ⊢
    linarith

theorem sum_le_length (stack : LCFSResidualStack.State)
    (h : ∀ r ∈ stack, r ≤ 1) : (stack.sum : ℝ) ≤ stack.length := by
  induction stack with
  | nil => simp
  | cons r rest ih =>
    have hr := h r (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    simp only [List.sum_cons, NNReal.coe_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hrReal : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith

/-- The last arrived packet's FIFO departure is at most the LCFS
population units of work after the observation time. Both workloads are
the same reflected unit-work input path. -/
theorem departure_le_time_add_length {gaps : Gaps}
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps)) {t : ℝ} {i : ℤ}
    (hi : Bracket gaps t i) :
    TwoSidedFifo.departure (anchor gaps) i ≤ t + (current gaps t).length := by
  have hw := current_workload hStable hi
  have hl := sum_le_length (current gaps t) (current_unit_bound gaps t)
  have hm := le_max_right (0 : ℝ)
    (TwoSidedFifo.waiting (anchor gaps) i + 1 - (t - anchor gaps i))
  rw [← hw] at hm
  unfold TwoSidedFifo.departure
  linarith

/-- On a common two-sided unit-work arrival path, physical FIFO
occupation never exceeds physical LCFS-PR occupation. This compares
counts, without matching arrival identities to completion ranks. -/
theorem population_le_lcfs {gaps : Gaps}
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

theorem measurable_population (t : ℝ) :
    Measurable (fun arrival : ℤ → ℝ => population arrival t) := by
  apply Measurable.tsum
  intro j
  exact Measurable.ite
    ((measurableSet_le (measurable_pi_apply j) measurable_const).inter
      (measurableSet_lt measurable_const
        (TwoSidedFifo.measurable_departure id (fun k => measurable_pi_apply k) j)))
    measurable_const measurable_const

theorem sampling_population_le {rate : ℝ≥0} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      population (anchor pair.1) pair.2 ≤
        ((current pair.1 pair.2).length : ℝ≥0∞) := by
  filter_upwards [ae_sampling_stable hr hRate,
    ae_finite_past_representation hr hRate] with pair hs hb
  obtain ⟨i, hi, _⟩ := hb 0
  simp only [add_zero] at hi
  exact population_le_lcfs hs hi

/-- An actual source-coupled stationary FIFO queue satisfies the required
unit-work population bound. No comparison of Palm laws is assumed. -/
theorem sampling_mean_bound {rate : ℝ≥0} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    (∫⁻ pair, population (anchor pair.1) pair.2
      ∂PoissonOriginCalibration.samplingLaw rate) ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  calc
    _ ≤ ∫⁻ pair, ((current pair.1 pair.2).length : ℝ≥0∞)
        ∂PoissonOriginCalibration.samplingLaw rate :=
      lintegral_mono_ae (sampling_population_le hr hRate)
    _ = _ := LCFSPopulationMean.sampling_population_mean hr hRate
end ButterflyQueues.FifoLCFSPopulation
