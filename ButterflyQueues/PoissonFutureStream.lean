module
public import ButterflyQueues.LCFSPoissonTails
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonFutureStream
open BilateralRenewal FiniteCountingWindows

def time (pair : Gaps × ℝ) (n : ℕ) : ℝ := anchor pair.1 ((n : ℤ) + 1) - pair.2
def stream (μ : Measure ℝ) : ℕ → ℝ := time (PoissonSourceDecoder.decode μ)

theorem measurable_stream (n : ℕ) : Measurable (fun μ => stream μ n) := by
  unfold stream time
  exact (((measurable_anchor ((n : ℤ) + 1)).comp measurable_fst).sub measurable_snd).comp
    PoissonSourceDecoder.measurable_decode

theorem monotone (μ : Measure ℝ) : Monotone (stream μ) := by
  intro i j hij
  exact sub_le_sub_right (anchor_monotone _ (by omega : (i : ℤ) + 1 ≤ (j : ℤ) + 1)) _

/-- Discarding the nonpositive half of the bilateral indexing retains
the entire future point measure, including all multiplicities. -/
theorem pair_restrict (pair : Gaps × ℝ) (hPhase : 0 ≤ pair.2) :
    (state pair).restrict (Ioi 0) = (natMeasure (time pair)).restrict (Ioi 0) := by
  rw [state, Measure.restrict_sum _ measurableSet_Ioi]
  rw [← Measure.sum_comp_equiv (Equiv.addRight (1 : ℤ))
    (fun i : ℤ => (Measure.dirac (anchor pair.1 i - pair.2)).restrict (Ioi 0))]
  rw [LCFSEmptyRoot.sum_int_of_negative_zero _ (fun i hi => ?_)]
  · rw [natMeasure, Measure.restrict_sum _ measurableSet_Ioi]
    rfl
  · change (Measure.dirac (anchor pair.1 (i + 1) - pair.2)).restrict (Ioi 0) = 0
    have hA := anchor_monotone pair.1 (show i + 1 ≤ 0 by omega)
    rw [anchor_zero] at hA
    rw [restrict_dirac' measurableSet_Ioi]
    simp only [mem_Ioi, not_lt.mpr (by linarith : anchor pair.1 (i + 1) - pair.2 ≤ 0), ite_false]

/-- This is an indexed representation of the supplied future arrivals,
not a new independent source having the same marginal rate. -/
theorem ae_represents {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      (natMeasure (stream μ)).restrict (Ioi 0) = μ.restrict (Ioi 0) := by
  have hGood := (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae
    (PoissonSourceDecoder.ae_good hr)
  filter_upwards [hGood, PoissonSourceDecoder.state_decode_ae hr] with μ hg hs
  exact (pair_restrict (PoissonSourceDecoder.decode μ) hg.2.1.1.le).symm.trans
    (congrArg (fun ν : Measure ℝ => ν.restrict (Ioi 0)) hs)

theorem ae_future {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, Tendsto (stream μ) atTop atTop := by
  filter_upwards [LCFSPoissonTails.ae_future hr] with μ hf
  apply tendsto_atTop.2
  intro b
  filter_upwards [hf.eventually (eventually_ge_atTop (b + (PoissonSourceDecoder.decode μ).2))] with n hn
  have hA := anchor_monotone (PoissonSourceDecoder.decode μ).1 (show (n : ℤ) ≤ (n : ℤ) + 1 by omega)
  dsimp only [stream, time]
  linarith

/-- Any proper ordered stream which agrees with the actual Poisson
measure after a finite nonnegative time has the same future indexed tail. -/
theorem ae_equivalent_of_future_eq {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ a : ℕ → ℝ,
      Monotone a → Tendsto a atTop atTop → ∀ T : ℝ, 0 ≤ T →
      (natMeasure a).restrict (Ioi T) = μ.restrict (Ioi T) →
        TailCoupling.Equivalent a (stream μ) := by
  filter_upwards [ae_represents hr, ae_future hr] with μ hm hf
  intro a ha hfa T hT hEq
  apply OrderedNatPoints.equivalent_of_future_eq ha (monotone μ) hfa hf T
  have h := congrArg (fun ν : Measure ℝ => ν.restrict (Ioi T)) hm
  have hSub : Ioi T ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt hT hx
  simp only [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hSub] at h
  exact hEq.trans h.symm
end ButterflyQueues.PoissonFutureStream
