module
public import ButterflyQueues.FifoPSPopulation
public import ButterflyQueues.PoissonFutureStream
public import ButterflyQueues.FifoPopulationAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.FifoPSFutureComparison
open BilateralRenewal

theorem departure_le_stationary (gaps : Gaps) (phase : ℝ)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps)) (hFirst : phase ≤ anchor gaps 1) (n : ℕ) :
    FifoInitialState.departure (PoissonFutureStream.time (gaps, phase)) 0 n ≤
      TwoSidedFifo.departure (anchor gaps) ((n : ℤ) + 1) - phase := by
  rw [FifoInitialState.empty_eq]
  induction n with
  | zero =>
    have h := TwoSidedFifo.arrival_add_one_le_departure (anchor gaps) hStable 1
    simp only [fifoDeparture_zero, PoissonFutureStream.time, Nat.cast_zero, zero_add, Prod.fst, Prod.snd]
    rw [max_eq_left (sub_nonneg.mpr hFirst)]
    linarith
  | succ n ih =>
    have h := TwoSidedFifo.arrival_add_one_le_departure (anchor gaps) hStable ((n : ℤ) + 1 + 1)
    have hs := TwoSidedFifo.departure_succ_ge (anchor gaps) hStable ((n : ℤ) + 1)
    rw [fifoDeparture_succ]
    simp only [PoissonFutureStream.time, Nat.cast_add, Nat.cast_one, Prod.fst, Prod.snd]
    have hMax : max (anchor gaps ((n : ℤ) + 1 + 1) - phase)
        (fifoDeparture (PoissonFutureStream.time (gaps, phase)) n) ≤
        TwoSidedFifo.departure (anchor gaps) ((n : ℤ) + 1 + 1) - phase - 1 :=
      max_le (by linarith) (by linarith)
    linarith

/-- An initially empty FIFO queue on the future of a bilateral input
has no more jobs than the stationary PS queue on that same input. -/
theorem population_le_ps (gaps : Gaps) (phase : ℝ)
    (hStable : TwoSidedFifo.BackwardStable (anchor gaps)) (hFirst : phase ≤ anchor gaps 1)
    (time : ℝ) (i : ℤ) (hi : PSStationaryState.Bracket gaps (phase + time) i) :
    FifoPopulationAccounting.population (PoissonFutureStream.time (gaps, phase)) time ≤
      ((PSStationaryState.current gaps (phase + time)).length : ENNReal) := by
  classical
  let live : ℤ → ENNReal := fun j =>
    if anchor gaps j ≤ phase + time ∧ phase + time < TwoSidedFifo.departure (anchor gaps) j then 1 else 0
  calc
    _ ≤ ∑' n : ℕ, live ((n : ℤ) + 1) := by
      apply ENNReal.tsum_le_tsum
      intro n
      dsimp only [FifoPopulationAccounting.population, live]
      split_ifs with hFinite hStationary hStationary
      · exact le_rfl
      · exfalso
        apply hStationary
        have hd := departure_le_stationary gaps phase hStable hFirst n
        have ha := hFinite.1
        have ht := hFinite.2
        simp only [PoissonFutureStream.time, Prod.fst, Prod.snd] at ha
        exact ⟨by linarith, by linarith⟩
      · exact bot_le
      · exact le_rfl
    _ ≤ ∑' j : ℤ, live j := tsum_comp_le_tsum_of_injective (f := fun n : ℕ => (n : ℤ) + 1) (by intro a b h; dsimp only at h; omega) live
    _ ≤ _ := FifoPSPopulation.population_le_ps hStable hi

theorem sampling_population_le {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ time : ℝ,
      FifoPopulationAccounting.population (PoissonFutureStream.time pair) time ≤
        ((PSStationaryState.current pair.1 (pair.2 + time)).length : ENNReal) := by
  filter_upwards [PoissonSourceDecoder.ae_good hr, LCFSStationaryStack.ae_sampling_stable hr hRate,
    LCFSStationaryStack.ae_finite_past_representation hr hRate] with pair hg hs hb
  have hOne : anchor pair.1 1 = roof pair.1 := by
    simpa only [zero_add, anchor_zero, roof] using anchor_succ pair.1 0
  intro time
  obtain ⟨i, hi, _⟩ := hb time
  exact population_le_ps pair.1 pair.2 hs (hg.2.1.2.trans_eq hOne.symm) time i hi

theorem source_population_le {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ time : ℝ,
      FifoPopulationAccounting.population (PoissonFutureStream.stream μ) time ≤
        ((PSJointQueue.stateFromInput time μ).length : ENNReal) :=
  (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae (sampling_population_le hr hRate)
end ButterflyQueues.FifoPSFutureComparison
