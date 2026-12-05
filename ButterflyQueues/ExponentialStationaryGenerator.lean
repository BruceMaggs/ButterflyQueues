module
public import ButterflyQueues.ExponentialSourceReversal
public import ButterflyQueues.ExponentialSourceFactorization

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.ExponentialStationaryGenerator
open BilateralRenewal

/-- Coordinates 0 and 1 are the age and residual at the observation origin.
All negative coordinates are past gaps, and coordinates >=2 are future gaps. -/
def restIndex (i : IIDSplit.NonzeroIndex) : ℤ := if i.val < 0 then i.val else i.val + 1

theorem restIndex_injective : Function.Injective restIndex := by
  intro i j h
  apply Subtype.ext
  unfold restIndex at h
  split_ifs at h <;> have hi := i.property <;> have hj := j.property <;> omega

theorem restIndex_avoids (i : IIDSplit.NonzeroIndex) : restIndex i ≠ 0 ∧ restIndex i ≠ 1 := by
  have hi := i.property
  unfold restIndex
  split_ifs <;> omega

def rest (array : Gaps) : IIDSplit.NonzeroIndex → ℝ≥0 := fun i => array (restIndex i)
def halves (array : Gaps) : ℝ × ℝ := ((array 0 : ℝ), (array 1 : ℝ))
def data (array : Gaps) : ExponentialSourceFactorization.Rest × (ℝ × ℝ) :=
  (rest array, halves array)

theorem measurable_rest : Measurable rest :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (restIndex i))
theorem measurable_halves : Measurable halves :=
  (measurable_coe_nnreal_real.comp (measurable_pi_apply (0 : ℤ))).prodMk
    (measurable_coe_nnreal_real.comp (measurable_pi_apply (1 : ℤ)))
theorem measurable_data : Measurable data := measurable_rest.prodMk measurable_halves

theorem rest_halves_independent {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun rest halves (EquilibriumExponential.gapProcessLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have hAll : iIndepFun (fun i : ℤ => fun array : Gaps => array i)
      (EquilibriumExponential.gapProcessLaw rate) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hGroups := hAll.indepFun_set {i : ℤ | i ≠ 0 ∧ i ≠ 1} {i : ℤ | i = 0 ∨ i = 1}
    (Set.disjoint_left.mpr (fun i hi hj => by
      change i ≠ 0 ∧ i ≠ 1 at hi
      change i = 0 ∨ i = 1 at hj
      omega)) (fun i => measurable_pi_apply i)
  exact hGroups.comp
    (measurable_pi_iff.mpr (fun i : IIDSplit.NonzeroIndex =>
      measurable_pi_apply (⟨restIndex i, restIndex_avoids i⟩ : {j : ℤ // j ≠ 0 ∧ j ≠ 1})))
    ((measurable_coe_nnreal_real.comp
      (measurable_pi_apply (⟨0, Or.inl rfl⟩ : {j : ℤ // j = 0 ∨ j = 1}))).prodMk
      (measurable_coe_nnreal_real.comp
        (measurable_pi_apply (⟨1, Or.inr rfl⟩ : {j : ℤ // j = 0 ∨ j = 1}))))

theorem data_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving data (EquilibriumExponential.gapProcessLaw rate)
      ((IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        ((expMeasure (rate : ℝ)).prod (expMeasure (rate : ℝ)))) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  have hRest : (EquilibriumExponential.gapProcessLaw rate).map rest =
      IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate) :=
    Measure.map_infinitePi_infinitePi_of_inj restIndex_injective
  have hHalves : MeasurePreserving halves (EquilibriumExponential.gapProcessLaw rate)
      ((expMeasure (rate : ℝ)).prod (expMeasure (rate : ℝ))) := by
    have hPair : MeasurePreserving (fun array : Gaps => (array 0, array 1))
        (EquilibriumExponential.gapProcessLaw rate)
        ((EquilibriumExponential.gapMeasure rate).prod (EquilibriumExponential.gapMeasure rate)) :=
      ⟨(measurable_pi_apply (0 : ℤ)).prodMk (measurable_pi_apply (1 : ℤ)),
        Measure.infinitePi_map_eval_prod (by omega : (0 : ℤ) ≠ 1)⟩
    have hCoe : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (EquilibriumExponential.gapMeasure rate)
        (expMeasure (rate : ℝ)) := ⟨measurable_coe_nnreal_real, EquilibriumExponential.gapMeasure_map_coe hr⟩
    exact (hCoe.prod hCoe).comp hPair
  refine ⟨measurable_data, ?_⟩
  have h := (rest_halves_independent hr).map_prod_eq_prod_map_map
    measurable_rest.aemeasurable measurable_halves.aemeasurable
  rw [hRest, hHalves.map_eq] at h
  exact h

def sample (array : Gaps) : Gaps × ℝ := ExponentialSourceFactorization.rebuild (data array)

theorem measurable_sample : Measurable sample :=
  ExponentialSourceFactorization.measurable_rebuild.comp measurable_data

/-- A single iid exponential array generates the actual stationary gap/phase
law, with independent coordinate groups for the complete past and future. -/
theorem sample_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving sample (EquilibriumExponential.gapProcessLaw rate)
      (PoissonOriginCalibration.samplingLaw rate) := by
  have hRebuild : MeasurePreserving ExponentialSourceFactorization.rebuild
      ((IIDSplit.restLaw (EquilibriumExponential.gapMeasure rate)).prod
        ((expMeasure (rate : ℝ)).prod (expMeasure (rate : ℝ))))
      (PoissonOriginCalibration.samplingLaw rate) := by
    refine ⟨ExponentialSourceFactorization.measurable_rebuild, ?_⟩
    rw [← ExponentialSourceFactorization.data_distribution hr,
      Measure.map_map ExponentialSourceFactorization.measurable_rebuild
        ExponentialSourceFactorization.measurable_data,
      show ExponentialSourceFactorization.rebuild ∘ ExponentialSourceFactorization.data = id from
        funext ExponentialSourceFactorization.rebuild_data, Measure.map_id]
  exact hRebuild.comp (data_preserving hr)

theorem sample_phase (array : Gaps) : (sample array).2 = (array 0 : ℝ) := rfl

theorem sample_gap_zero (array : Gaps) : (sample array).1 0 = array 0 + array 1 := by
  simp [sample, ExponentialSourceFactorization.rebuild, data, halves, Real.toNNReal_add]

theorem sample_gap_nonzero (array : Gaps) (i : ℤ) (hi : i ≠ 0) :
    (sample array).1 i = array (if i < 0 then i else i + 1) := by
  simp [sample, ExponentialSourceFactorization.rebuild, data, rest, restIndex, hi]

end ButterflyQueues.ExponentialStationaryGenerator
