module
public import ButterflyQueues.LCFSQuasiReversibility
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSArrivalMean
open BilateralRenewal LCFSSourcePaths LCFSAssemblyPermutation LCFSTraceCovariance

def lifetime (gaps : Gaps) : ℝ := (busyCount (anchor gaps) 0 : ℝ)

theorem measurable_count : Measurable (fun gaps : Gaps => busyCount (anchor gaps) 0) :=
  (measurable_busyCount 0).comp (measurable_pi_iff.mpr measurable_anchor)

theorem count_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (concreteLaw (rate : ℝ)).map Prod.fst =
      (EquilibriumExponential.gapProcessLaw rate).map (fun gaps => busyCount (anchor gaps) 0) := by
  unfold concreteLaw
  rw [Measure.map_map measurable_fst measurable_trace]
  exact LCFSParsedTree.count_law_from_source hr hRate

theorem lifetime_integrable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable lifetime (EquilibriumExponential.gapProcessLaw rate) := by
  have hCount := LCFSConcreteMoment.concrete_count_integrable hr hRate
  have hCast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have hPush : Integrable (fun n : ℕ => (n : ℝ)) ((concreteLaw (rate : ℝ)).map Prod.fst) :=
    (integrable_map_measure hCast.aestronglyMeasurable measurable_fst.aemeasurable).2 hCount
  rw [count_law hr hRate] at hPush
  exact (integrable_map_measure hCast.aestronglyMeasurable measurable_count.aemeasurable).1 hPush

/-- The arrival-indexed lifetime of an actual unit-work LCFS-PR packet
has mean 1/(1-rate). This uses the original independent exponential gaps,
not an assumed stationary population distribution. -/
theorem lifetime_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ gaps : Gaps, lifetime gaps ∂EquilibriumExponential.gapProcessLaw rate) = 1 / (1 - (rate : ℝ)) := by
  have hNat : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  have hSource : MeasurePreserving (fun gaps : Gaps => busyCount (anchor gaps) 0)
      (EquilibriumExponential.gapProcessLaw rate)
      ((EquilibriumExponential.gapProcessLaw rate).map (fun gaps => busyCount (anchor gaps) 0)) := ⟨measurable_count, rfl⟩
  have hConcrete : MeasurePreserving (Prod.fst : Trace → ℕ) (concreteLaw (rate : ℝ))
      ((EquilibriumExponential.gapProcessLaw rate).map (fun gaps => busyCount (anchor gaps) 0)) :=
    ⟨measurable_fst, count_law hr hRate⟩
  exact (LCFSBusyMean.integral_of_preserving hSource hNat).trans
    ((LCFSBusyMean.integral_of_preserving hConcrete hNat).symm.trans (LCFSConcreteMoment.concrete_count_mean hr hRate))

theorem lifetime_eq_sojourn (gaps : Gaps) : lifetime gaps = departure (anchor gaps) 0 - anchor gaps 0 := by
  unfold lifetime departure
  ring

theorem rebase_preserving {rate : ℝ≥0} (hr : 0 < rate) (i : ℤ) :
    MeasurePreserving (fun gaps => LCFSRebase.rebase gaps i)
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.gapProcessLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  refine ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply (j + i)), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => EquilibriumExponential.gapMeasure rate) (f := fun j : ℤ => j + i)
    (fun _ _ h => add_right_cancel h)

theorem lifetime_rebase (gaps : Gaps) (i : ℤ) :
    lifetime (LCFSRebase.rebase gaps i) = departure (anchor gaps) i - anchor gaps i := by
  unfold lifetime
  rw [LCFSRebase.anchor_eq, busyCount_translate, busyCount_relabel, zero_add]
  unfold departure
  ring

/-- Every tagged arrival index has the same finite mean LCFS-PR delay. -/
theorem sojourn_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (i : ℤ) :
    Integrable (fun gaps : Gaps => departure (anchor gaps) i - anchor gaps i) (EquilibriumExponential.gapProcessLaw rate) ∧
    (∫ gaps : Gaps, (departure (anchor gaps) i - anchor gaps i) ∂EquilibriumExponential.gapProcessLaw rate) =
      1 / (1 - (rate : ℝ)) := by
  have hp := rebase_preserving hr i
  have hm : Measurable lifetime := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_count
  have he : (fun gaps : Gaps => departure (anchor gaps) i - anchor gaps i) =
      lifetime ∘ (fun gaps => LCFSRebase.rebase gaps i) := by
    funext gaps
    exact (lifetime_rebase gaps i).symm
  rw [he]
  refine ⟨hp.integrable_comp_of_integrable (lifetime_integrable hr hRate), ?_⟩
  exact (LCFSBusyMean.integral_of_preserving hp hm).trans (lifetime_mean hr hRate)
end ButterflyQueues.LCFSArrivalMean
