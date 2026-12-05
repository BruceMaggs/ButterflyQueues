module
public import ButterflyQueues.RenewalPalmOverlap
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RenewalPalmTransport
open BilateralRenewal RenewalPalmOverlap

/-- Relabel a single packet contribution to the renewal root while
retaining its exact observation-window overlap. -/
theorem term_relabel {rate : ℝ≥0} (hr : 0 < rate)
    (f : Gaps → ℤ → ℝ≥0∞) (hf : ∀ i, Measurable (fun gaps => f gaps i))
    (hCov : ∀ gaps i, f gaps i = f (LCFSRebase.rebase gaps i) 0) (i : ℤ) :
    (∫⁻ gaps, f gaps i * overlap gaps i ∂EquilibriumExponential.gapProcessLaw rate) =
      ∫⁻ gaps, f gaps 0 * weight gaps (-i) ∂EquilibriumExponential.gapProcessLaw rate := by
  have hp := LCFSArrivalMean.rebase_preserving hr i
  calc
    _ = ∫⁻ gaps, f (LCFSRebase.rebase gaps i) 0 * weight (LCFSRebase.rebase gaps i) (-i)
        ∂EquilibriumExponential.gapProcessLaw rate := by
      apply lintegral_congr
      intro gaps
      rw [hCov gaps i, overlap_rebase]
    _ = _ := hp.lintegral_comp ((hf 0).mul (measurable_weight (-i)))

/-- Discrete renewal mass transport: summing all observable packet
contributions in one time window gives the ordinary arrival-rooted mean.
The mark can depend on the complete two-sided queueing trajectory. -/
theorem sum_integrals {rate : ℝ≥0} (hr : 0 < rate)
    (f : Gaps → ℤ → ℝ≥0∞) (hf : ∀ i, Measurable (fun gaps => f gaps i))
    (hCov : ∀ gaps i, f gaps i = f (LCFSRebase.rebase gaps i) 0) :
    (∑' i : ℤ, ∫⁻ gaps, f gaps i * overlap gaps i ∂EquilibriumExponential.gapProcessLaw rate) =
      ∫⁻ gaps, f gaps 0 ∂EquilibriumExponential.gapProcessLaw rate := by
  calc
    _ = ∑' i : ℤ, ∫⁻ gaps, f gaps 0 * weight gaps (-i) ∂EquilibriumExponential.gapProcessLaw rate :=
      tsum_congr (fun i => term_relabel hr f hf hCov i)
    _ = ∫⁻ gaps, ∑' i : ℤ, f gaps 0 * weight gaps (-i) ∂EquilibriumExponential.gapProcessLaw rate :=
      (lintegral_tsum (fun i => ((hf 0).mul (measurable_weight (-i))).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [EquilibriumExponential.clock_ae_regular hr] with gaps hg
      have hs : (∑' i : ℤ, weight gaps (-i)) = 1 :=
        ((Equiv.neg ℤ).tsum_eq (weight gaps)).trans (weights_sum gaps hg.2.1 hg.2.2)
      rw [ENNReal.tsum_mul_left, hs, mul_one]
end ButterflyQueues.RenewalPalmTransport
