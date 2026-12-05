module
public import ButterflyQueues.IIDArrayPair

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSCycleRootSampling
open LCFSConcreteCycles LCFSAssemblyPermutation LCFSBusyRegeneration

abbrev Mark := Trace × ℝ≥0

def arrayRoof (array : ℤ → Mark) : ℝ :=
  (array (-1)).2 / 2 + (array 0).2 / 2 + ((array 0).1.1 : ℝ)

def arrayFuture (array : ℤ → Mark) (n : ℕ) : Block :=
  ((array ((n : ℤ) + 1)).1, ((array ((n : ℤ) + 1)).2 : ℝ))

theorem measurable_arrayRoof : Measurable arrayRoof := by
  exact (((measurable_coe_nnreal_real.comp (measurable_pi_apply (-1 : ℤ)).snd).div_const 2).add
    ((measurable_coe_nnreal_real.comp (measurable_pi_apply (0 : ℤ)).snd).div_const 2)).add
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply (0 : ℤ)).fst.fst)

theorem measurable_arrayFuture : Measurable arrayFuture :=
  measurable_pi_iff.mpr (fun n => (measurable_pi_apply ((n : ℤ) + 1)).fst.prodMk
    (measurable_coe_nnreal_real.comp (measurable_pi_apply ((n : ℤ) + 1)).snd))

theorem array_roof_future_independent (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IndepFun arrayRoof arrayFuture (Measure.infinitePi (fun _ : ℤ => μ)) := by
  have hAll : iIndepFun (fun i : ℤ => fun array : ℤ → Mark => array i)
      (Measure.infinitePi (fun _ : ℤ => μ)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hGroups := hAll.indepFun_set {i : ℤ | i ≤ 0} {i : ℤ | 0 < i}
    (Set.disjoint_left.mpr (fun i hi hj => by
      change i ≤ 0 at hi
      change 0 < i at hj
      omega)) (fun i => measurable_pi_apply i)
  exact hGroups.comp
    (show Measurable (fun past : {i : ℤ // i ≤ 0} → Mark =>
        (past ⟨-1, by omega⟩).2 / 2 + (past ⟨0, le_rfl⟩).2 / 2 +
          ((past ⟨0, le_rfl⟩).1.1 : ℝ)) from
      (((measurable_coe_nnreal_real.comp (measurable_pi_apply (⟨-1, by omega⟩ : {i : ℤ // i ≤ 0})).snd).div_const 2).add
        ((measurable_coe_nnreal_real.comp (measurable_pi_apply (⟨0, le_rfl⟩ : {i : ℤ // i ≤ 0})).snd).div_const 2)).add
          ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
            (measurable_pi_apply (⟨0, le_rfl⟩ : {i : ℤ // i ≤ 0})).fst.fst))
    (measurable_pi_iff.mpr (fun n : ℕ =>
      (measurable_pi_apply (⟨(n : ℤ) + 1, by omega⟩ : {i : ℤ // 0 < i})).fst.prodMk
        (measurable_coe_nnreal_real.comp
          (measurable_pi_apply (⟨(n : ℤ) + 1, by omega⟩ : {i : ℤ // 0 < i})).snd)))

def futureBlocks (data : Base) : ℕ → Block := arrayFuture (IIDArrayPair.zip data)

theorem measurable_futureBlocks : Measurable futureBlocks :=
  measurable_arrayFuture.comp IIDArrayPair.measurable_zip

theorem zip_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving (IIDArrayPair.zip (ι := ℤ)) (baseLaw rate)
      (Measure.infinitePi (fun _ : ℤ =>
        (LCFSTraceCovariance.concreteLaw (rate : ℝ)).prod (EquilibriumExponential.gapMeasure rate))) := by
  have := LCFSTraceCovariance.concreteLaw_probability hr
  have := EquilibriumExponential.gapMeasure_probability hr
  exact IIDArrayPair.zip_preserving _ _

theorem roof_future_independent {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun roof futureBlocks (baseLaw rate) := by
  have := LCFSTraceCovariance.concreteLaw_probability hr
  have := EquilibriumExponential.gapMeasure_probability hr
  have hi := IIDArrayPair.pullback_indep (zip_preserving hr) measurable_arrayRoof
    measurable_arrayFuture (array_roof_future_independent
      ((LCFSTraceCovariance.concreteLaw (rate : ℝ)).prod (EquilibriumExponential.gapMeasure rate)))
  have hRoof : roof = arrayRoof ∘ IIDArrayPair.zip := by
    funext data
    exact roof_formula data
  rw [hRoof]
  exact hi

theorem futureBlocks_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving futureBlocks (baseLaw rate)
      (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))) := by
  have := LCFSTraceCovariance.concreteLaw_probability hr
  have := EquilibriumExponential.gapMeasure_probability hr
  let μ : Measure Mark :=
    (LCFSTraceCovariance.concreteLaw (rate : ℝ)).prod (EquilibriumExponential.gapMeasure rate)
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hSelect : MeasurePreserving (fun array : ℤ → Mark => fun n : ℕ => array ((n : ℤ) + 1))
      (Measure.infinitePi (fun _ : ℤ => μ)) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j h => by omega)⟩
  have hMark : MeasurePreserving (fun mark : Mark => (mark.1, (mark.2 : ℝ))) μ
      (blockLaw (rate : ℝ)) := (MeasurePreserving.id (LCFSTraceCovariance.concreteLaw (rate : ℝ))).prod
        ⟨measurable_coe_nnreal_real, EquilibriumExponential.gapMeasure_map_coe hr⟩
  have hCoerce : MeasurePreserving (fun array : ℕ → Mark => fun n => (array n |>.1, (array n |>.2 : ℝ)))
      (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))) := by
    refine ⟨measurable_pi_iff.mpr (fun n =>
      (measurable_pi_apply n).fst.prodMk (measurable_coe_nnreal_real.comp (measurable_pi_apply n).snd)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hMark.measurable)]
    simp_rw [hMark.map_eq]
  exact hCoerce.comp (hSelect.comp (zip_preserving hr))

/-- Future busy/idle blocks after the next busy root retain their iid law
under the actual length-biased stationary cycle sampling. -/
theorem stationary_futureBlocks_preserving {rate : ℝ≥0} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) :
    MeasurePreserving (fun pair : Base × ℝ => futureBlocks pair.1) (sampleLaw rate)
      (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))) := by
  have := baseLaw_probability hr
  have hMass : (frequency rate : ℝ≥0∞) *
      (∫⁻ data, ENNReal.ofReal (roof data) ∂baseLaw rate) = 1 := by
    change ENNReal.ofReal ((∫ data : Base, roof data ∂baseLaw rate)⁻¹) * _ = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (roof_integrable hr hRate)
      (Filter.Eventually.of_forall roof_nonneg),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (roof_mean_positive hr hRate).le),
      inv_mul_cancel₀ (ne_of_gt (roof_mean_positive hr hRate)), ENNReal.ofReal_one]
  have h := IndependentCycleSampling.future_preserving (baseLaw rate) roof measurable_roof
    (frequency rate) hMass futureBlocks measurable_futureBlocks (roof_future_independent hr)
  rw [(futureBlocks_preserving hr).map_eq] at h
  exact h

end ButterflyQueues.LCFSCycleRootSampling
