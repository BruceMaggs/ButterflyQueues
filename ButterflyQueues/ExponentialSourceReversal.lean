module
public import ButterflyQueues.LCFSStationaryIdentification

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

namespace ButterflyQueues.ExponentialSourceReversal
open BilateralRenewal

def reverseGaps (gaps : Gaps) : Gaps := fun i => gaps (-i)

theorem reverseGaps_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving reverseGaps (EquilibriumExponential.gapProcessLaw rate)
      (EquilibriumExponential.gapProcessLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  exact ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (-i)),
    Measure.map_infinitePi_infinitePi_of_inj neg_injective⟩

theorem roof_reverse (gaps : Gaps) : roof (reverseGaps gaps) = roof gaps := by
  simp [roof, reverseGaps]

theorem anchor_reverse (gaps : Gaps) (i : ℤ) :
    anchor (reverseGaps gaps) i = roof gaps - anchor gaps (1 - i) := by
  symm
  apply anchor_unique (reverseGaps gaps) (fun j => roof gaps - anchor gaps (1 - j)) _ _ i
  · have h := anchor_succ gaps 0
    simp only [zero_add, anchor_zero] at h
    simp only [sub_zero]
    change (gaps 0 : ℝ) - anchor gaps 1 = 0
    linarith
  · intro j
    have h := anchor_succ gaps (-j)
    change roof gaps - anchor gaps (1 - (j + 1)) =
      (roof gaps - anchor gaps (1 - j)) + (gaps (-j) : ℝ)
    rw [show 1 - (j + 1) = -j by omega, show 1 - j = -j + 1 by omega]
    linarith

theorem state_reverse (pair : Gaps × ℝ) :
    state (reverseGaps pair.1, roof pair.1 - pair.2) = PoissonDeparture.reflect (state pair) := by
  unfold state PoissonDeparture.reflect
  rw [Measure.map_sum measurable_neg.aemeasurable]
  simp_rw [Measure.map_dirac' measurable_neg]
  have hPoint : (fun i : ℤ => Measure.dirac
      (anchor (reverseGaps pair.1) i - (roof pair.1 - pair.2))) =
      fun i : ℤ => Measure.dirac (-(anchor pair.1 (1 - i) - pair.2)) := by
    funext i
    rw [anchor_reverse]
    congr 1
    ring
  rw [hPoint]
  let e : ℤ ≃ ℤ := {
    toFun := fun i => 1 - i
    invFun := fun i => 1 - i
    left_inv := fun i => by dsimp; omega
    right_inv := fun i => by dsimp; omega }
  exact Measure.sum_comp_equiv e (fun i : ℤ => Measure.dirac (-(anchor pair.1 i - pair.2)))

/-- The actual two-sided equilibrium exponential source is invariant under
reflection, including its random phase and the associated length bias. -/
theorem source_reflection_preserving (rate : ℝ≥0) :
    MeasurePreserving PoissonDeparture.reflect (EquilibriumExponential.sourceLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
  by_cases hZero : rate = 0
  · subst rate
    refine ⟨PoissonDeparture.measurable_reflect, ?_⟩
    simp [EquilibriumExponential.sourceLaw, Measure.map_dirac' PoissonDeparture.measurable_reflect,
      PoissonDeparture.reflect]
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hZero
    have := EquilibriumExponential.gapProcess_probability hr
    have h := CycleReversal.observable_reverse_preserving
      (EquilibriumExponential.gapProcessLaw rate) reverseGaps (reverseGaps_preserving hr)
      roof measurable_roof roof_reverse rate state measurable_state
      PoissonDeparture.reflect PoissonDeparture.measurable_reflect state_reverse
    rw [CycleReversal.observable_law_eq_cycle _ _ measurable_roof _ _ measurable_state] at h
    simpa only [EquilibriumExponential.sourceLaw, ite_eq_right hZero] using h

/-- Complete output/input point-process law equality for the original
source-driven stationary LCFS-PR queue in the stable positive-rate regime. -/
theorem lcfs_departure_source_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSSourcePaths.law rate).map LCFSCycles.departureProcess = EquilibriumExponential.sourceLaw rate := by
  rw [LCFSStationaryIdentification.departure_reflected_source_law hr hRate,
    (source_reflection_preserving rate).map_eq]

end ButterflyQueues.ExponentialSourceReversal
