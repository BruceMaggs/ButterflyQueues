module
public import ButterflyQueues.LCFSTraceAssembly

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTraceCovariance
open LCFSAssemblyPermutation LCFSTraceAssembly

def branch (rate : ℝ≥0) (ν : Measure Trace) : Measure Trace :=
  (PoissonPattern.law rate ((volume : Measure unitInterval).prod ν)).map assemble

theorem pattern_reverse (rate : ℝ≥0) (ν : Measure Trace) [IsProbabilityMeasure ν] :
    (PoissonPattern.law rate ((volume : Measure unitInterval).prod ν)).map reverseChildren =
      PoissonPattern.law rate ((volume : Measure unitInterval).prod (ν.map LCFSTraceTransform.reverse)) := by
  have hp : MeasurePreserving LCFSTraceTransform.reverse ν (ν.map LCFSTraceTransform.reverse) :=
    ⟨LCFSTraceTransform.measurable_reverse, rfl⟩
  have hProd : MeasurePreserving reverseMark ((volume : Measure unitInterval).prod ν)
      ((volume : Measure unitInterval).prod (ν.map LCFSTraceTransform.reverse)) :=
    unitInterval.measurePreserving_symm.prod hp
  change (PoissonPattern.law rate _).map (List.map reverseMark) = _
  rw [pattern_map_probability rate _ reverseMark measurable_reverseMark, hProd.map_eq]

theorem iid_ae_finite (ν : Measure Trace) [IsProbabilityMeasure ν]
    (hf : ∀ᵐ value ∂ν, IsFiniteMeasure value.2) :
    ∀ᵐ marks ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval).prod ν),
      ∀ k : ℕ, IsFiniteMeasure (marks k).2.2 := by
  have hMark : ∀ᵐ mark ∂(volume : Measure unitInterval).prod ν, IsFiniteMeasure mark.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae hf
  rw [ae_all_iff]
  intro k
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => (volume : Measure unitInterval).prod ν) k).quasiMeasurePreserving.ae hMark

/-- The branching operator commutes with time reversal on finite child
traces. Uniform time marks are distinct almost surely. -/
theorem reverse_branch (rate : ℝ≥0) (ν : Measure Trace) [IsProbabilityMeasure ν]
    (hf : ∀ᵐ value ∂ν, IsFiniteMeasure value.2) :
    (branch rate ν).map LCFSTraceTransform.reverse = branch rate (ν.map LCFSTraceTransform.reverse) := by
  unfold branch
  rw [← pattern_reverse rate ν, Measure.map_map measurable_assemble measurable_reverseChildren,
    Measure.map_map LCFSTraceTransform.measurable_reverse measurable_assemble]
  rw [← PoissonPattern.encoded_cloud_law rate ((volume : Measure unitInterval).prod ν),
    Measure.map_map (LCFSTraceTransform.measurable_reverse.comp measurable_assemble) PoissonPattern.measurable_encode,
    Measure.map_map (measurable_assemble.comp measurable_reverseChildren) PoissonPattern.measurable_encode]
  apply Measure.map_congr
  have hFinite : ∀ᵐ sample ∂PoissonCloud.law rate ((volume : Measure unitInterval).prod ν),
      ∀ k : ℕ, IsFiniteMeasure (sample.2 k).2.2 :=
    (measurePreserving_snd (μ := poissonMeasure rate)
      (ν := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval).prod ν))).quasiMeasurePreserving.ae
        (iid_ae_finite ν hf)
  filter_upwards [PoissonPayloadKernel.ae_time_injective rate (volume : Measure unitInterval) ν,
    hFinite] with sample hi hfin
  have hLen : (PoissonPattern.encode sample).length = sample.1 := PoissonPatternRemoval.encode_length sample
  have hVector : vectorN sample.1 (PoissonPattern.encode sample) =
      ((fun i : Fin sample.1 => (sample.2 i.val).1), fun i : Fin sample.1 => (sample.2 i.val).2) := by
    apply Prod.ext <;> funext i <;>
      simp [vectorN, PoissonPattern.encode, PoissonPattern.takeMarks, PoissonPattern.vectorList]
  have hBirth : Function.Injective (vectorN (PoissonPattern.encode sample).length (PoissonPattern.encode sample)).1 := by
    rw [hLen, hVector]
    intro i j he
    exact Fin.ext (hi he)
  have hChild : ∀ i : Fin (PoissonPattern.encode sample).length,
      IsFiniteMeasure ((vectorN (PoissonPattern.encode sample).length (PoissonPattern.encode sample)).2 i).2 := by
    rw [hLen, hVector]
    exact fun i => hfin i.val
  exact (assemble_reverseChildren (PoissonPattern.encode sample) hBirth hChild).symm

def concreteLaw (rate : ℝ) : Measure Trace := (LCFSParsedTree.law rate).map trace

theorem concreteLaw_probability {rate : ℝ≥0} (hr : 0 < rate) : IsProbabilityMeasure (concreteLaw (rate : ℝ)) := by
  have := LCFSParsedTree.law_probability (rate := (rate : ℝ)) hr
  unfold concreteLaw
  infer_instance

theorem concreteLaw_finite (rate : ℝ) :
    ∀ᵐ value ∂concreteLaw rate, IsFiniteMeasure value.2 := by
  unfold concreteLaw
  apply (ae_map_iff measurable_trace.aemeasurable
    (FiniteMeasure.measurableSet_isFiniteMeasure.preimage measurable_snd)).2
  exact Filter.Eventually.of_forall LCFSTraceTransform.actual_trace_finite

theorem concreteLaw_positive (rate : ℝ) : ∀ᵐ value ∂concreteLaw rate, 0 < value.1 := by
  unfold concreteLaw
  apply (ae_map_iff measurable_trace.aemeasurable (measurableSet_lt measurable_const measurable_fst)).2
  exact Filter.Eventually.of_forall LCFSBusyTree.count_positive

theorem concreteLaw_fixed_point {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    concreteLaw (rate : ℝ) = branch rate (concreteLaw (rate : ℝ)) :=
  concrete_trace_fixed_point hr hRate

/-- Both the actual trace law and its reversal solve the same concrete
branching equation. Equality of these solutions still requires uniqueness. -/
theorem reversed_concrete_fixed_point {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (concreteLaw (rate : ℝ)).map LCFSTraceTransform.reverse =
      branch rate ((concreteLaw (rate : ℝ)).map LCFSTraceTransform.reverse) := by
  have := concreteLaw_probability hr
  conv_lhs => rw [concreteLaw_fixed_point hr hRate]
  exact reverse_branch rate _ (concreteLaw_finite (rate : ℝ))

end ButterflyQueues.LCFSTraceCovariance
