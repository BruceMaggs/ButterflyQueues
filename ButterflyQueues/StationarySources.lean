module
public import ButterflyQueues.EquilibriumExponential

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ButterflyQueues.StationarySources

noncomputable def law (ι : Type*) (rate : ℝ≥0) : Measure (ι → Measure ℝ) :=
  Measure.infinitePi (fun _ : ι => EquilibriumExponential.sourceLaw rate)

theorem probability (ι : Type*) (rate : ℝ≥0) : IsProbabilityMeasure (law ι rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  unfold law
  infer_instance

theorem independent (ι : Type*) (rate : ℝ≥0) :
    iIndepFun (fun i : ι => fun sources : ι → Measure ℝ => sources i) (law ι rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  exact iIndepFun_infinitePi (fun _ => measurable_id)

noncomputable def moveOrigin {ι : Type*} (h : ℝ) (sources : ι → Measure ℝ) : ι → Measure ℝ :=
  fun i => BilateralRenewal.moveOrigin h (sources i)

theorem measurable_moveOrigin (ι : Type*) (h : ℝ) :
    Measurable (moveOrigin (ι := ι) h) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (BilateralRenewal.measurable_moveOrigin h).comp (measurable_pi_apply i)

/-- The joint law of all sources is stationary under the same real-time
shift. Individual marginal stationarity alone would not be sufficient. -/
theorem moveOrigin_preserving (ι : Type*) (rate : ℝ≥0) (h : ℝ) :
    MeasurePreserving (moveOrigin (ι := ι) h) (law ι rate) (law ι rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  refine ⟨measurable_moveOrigin ι h, ?_⟩
  change (Measure.infinitePi (fun _ : ι => EquilibriumExponential.sourceLaw rate)).map
    (fun sources i => BilateralRenewal.moveOrigin h (sources i)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => BilateralRenewal.measurable_moveOrigin h)]
  simp_rw [EquilibriumExponential.sourceLaw_stationary rate h]
  rfl

theorem ae_locallyFinite (ι : Type*) [Countable ι] (rate : ℝ≥0) :
    ∀ᵐ sources ∂law ι rate, ∀ i : ι, EquilibriumExponential.LocallyFinite (sources i) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hOne : ∀ᵐ points ∂EquilibriumExponential.sourceLaw rate,
      EquilibriumExponential.LocallyFinite points := by
    by_cases hZero : rate = 0
    · simp only [EquilibriumExponential.sourceLaw, ite_eq_left hZero]
      apply (ae_dirac_iff EquilibriumExponential.measurableSet_locallyFinite).mpr
      intro n
      simp
    · exact EquilibriumExponential.sourceLaw_ae_locallyFinite (pos_iff_ne_zero.mpr hZero)
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => EquilibriumExponential.sourceLaw rate) i).quasiMeasurePreserving.ae hOne

end ButterflyQueues.StationarySources
