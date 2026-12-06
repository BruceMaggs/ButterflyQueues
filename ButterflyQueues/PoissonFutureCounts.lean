module
public import ButterflyQueues.NativePoissonFuture
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonFutureCounts
open BilateralRenewal FiniteCountingWindows

theorem ae_positive {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ n, 0 < PoissonFutureStream.stream μ n := by
  have h := (PoissonSourceDecoder.decode_preserving hr).quasiMeasurePreserving.ae
    (NativePoissonFuture.ae_phase_strict hr)
  filter_upwards [h] with μ hμ
  intro n
  have hOne : anchor (PoissonSourceDecoder.decode μ).1 1 = roof (PoissonSourceDecoder.decode μ).1 := by
    simpa only [zero_add, anchor_zero, roof] using anchor_succ (PoissonSourceDecoder.decode μ).1 0
  have hn := anchor_monotone (PoissonSourceDecoder.decode μ).1 (show (1 : ℤ) ≤ (n : ℤ) + 1 by omega)
  unfold PoissonFutureStream.stream PoissonFutureStream.time
  rw [hOne] at hn
  linarith [hμ.2]

theorem ae_points {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      natMeasure (PoissonFutureStream.stream μ) = μ.restrict (Ioi 0) := by
  filter_upwards [ae_positive hr, PoissonFutureStream.ae_represents hr] with μ hp hm
  have hSelf : (natMeasure (PoissonFutureStream.stream μ)).restrict (Ioi 0) =
      natMeasure (PoissonFutureStream.stream μ) := by
    unfold natMeasure
    rw [Measure.restrict_sum _ measurableSet_Ioi]
    apply congrArg Measure.sum
    funext n
    rw [restrict_dirac' measurableSet_Ioi]
    simp only [mem_Ioi, hp n, ite_true]
  exact hSelf.symm.trans hm

theorem ae_counts {rate : NNReal} (hr : 0 < rate) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate, ∀ time : ℝ,
      natMeasure (PoissonFutureStream.stream μ) (Iic time) = μ (Ioc 0 time) := by
  filter_upwards [ae_points hr] with μ hp
  intro time
  rw [hp, Measure.restrict_apply measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc, and_comm]
end ButterflyQueues.PoissonFutureCounts
