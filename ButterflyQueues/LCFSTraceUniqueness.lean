module
public import ButterflyQueues.LCFSTraceCovariance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSTraceUniqueness
open LCFSAssemblyPermutation LCFSTraceAssembly LCFSTraceCovariance

def small (n : ℕ) : Set Trace := {value | value.1 < n}
def markSmall (n : ℕ) : Set (unitInterval × Trace) := {mark | mark.2 ∈ small n}

theorem measurableSet_small (n : ℕ) : MeasurableSet (small n) :=
  measurableSet_lt measurable_fst measurable_const

theorem measurableSet_markSmall (n : ℕ) : MeasurableSet (markSmall n) :=
  (measurableSet_small n).preimage measurable_snd

theorem assembly_small (n : ℕ) :
    assemble ⁻¹' small (n + 1) ⊆ PoissonPattern.inside (markSmall n) := by
  intro children h k hk
  let i : Fin children.length := ⟨k, hk⟩
  have hTerm : ((vectorN children.length children).2 i).1 ≤
      ∑ j : Fin children.length, ((vectorN children.length children).2 j).1 :=
    Finset.single_le_sum (f := fun j : Fin children.length => ((vectorN children.length children).2 j).1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  change 1 + (∑ j : Fin children.length, ((vectorN children.length children).2 j).1) < n + 1 at h
  change (children[k]?.getD default).2.1 < n
  change (children[k]?.getD default).2.1 ≤ _ at hTerm
  omega

theorem pattern_restrict_congr {E : Type*} [MeasurableSpace E] [Inhabited E]
    (rate : ℝ≥0) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set E) (hs : MeasurableSet s) (h : μ.restrict s = ν.restrict s) :
    (PoissonPattern.law rate μ).restrict (PoissonPattern.inside s) =
      (PoissonPattern.law rate ν).restrict (PoissonPattern.inside s) := by
  have hMass : μ s = ν s := by
    have hh := congrArg (fun m : Measure E => m Set.univ) h
    simpa only [Measure.restrict_apply_univ] using hh
  have hComplement : μ.real sᶜ = ν.real sᶜ := by
    simp only [measureReal_def, measure_compl hs (measure_ne_top μ s),
      measure_compl hs (measure_ne_top ν s), measure_univ, hMass]
  rw [PoissonPattern.restrict_inside rate μ hs, PoissonPattern.restrict_inside rate ν hs,
    hComplement, h]

theorem mark_restrict (μ : Measure Trace) [SFinite μ] (n : ℕ) :
    ((volume : Measure unitInterval).prod μ).restrict (markSmall n) =
      (volume : Measure unitInterval).prod (μ.restrict (small n)) := by
  have hSet : markSmall n = (Set.univ : Set unitInterval) ×ˢ small n := by ext mark; simp [markSmall]
  rw [hSet, ← Measure.prod_restrict, Measure.restrict_univ]

theorem map_restrict_congr {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ ν : Measure E) (f : E → F) (hf : Measurable f) (s : Set E) (t : Set F)
    (ht : MeasurableSet t) (hSub : f ⁻¹' t ⊆ s) (h : μ.restrict s = ν.restrict s) :
    (μ.map f).restrict t = (ν.map f).restrict t := by
  rw [Measure.restrict_map hf ht, Measure.restrict_map hf ht]
  congr 1
  calc
    μ.restrict (f ⁻¹' t) = (μ.restrict s).restrict (f ⁻¹' t) := by
      rw [Measure.restrict_restrict (ht.preimage hf), Set.inter_eq_left.mpr hSub]
    _ = (ν.restrict s).restrict (f ⁻¹' t) := by rw [h]
    _ = ν.restrict (f ⁻¹' t) := by
      rw [Measure.restrict_restrict (ht.preimage hf), Set.inter_eq_left.mpr hSub]

theorem branch_cutoff_congr (rate : ℝ≥0) (μ ν : Measure Trace)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ)
    (h : μ.restrict (small n) = ν.restrict (small n)) :
    (branch rate μ).restrict (small (n + 1)) = (branch rate ν).restrict (small (n + 1)) := by
  have hMark : (((volume : Measure unitInterval).prod μ).restrict (markSmall n)) =
      (((volume : Measure unitInterval).prod ν).restrict (markSmall n)) := by
    rw [mark_restrict μ n, mark_restrict ν n, h]
  exact map_restrict_congr _ _ assemble measurable_assemble _ _ (measurableSet_small _)
    (assembly_small n) (pattern_restrict_congr rate _ _ _ (measurableSet_markSmall n) hMark)

/-- There is at most one probability law of finite integer-count traces
solving the branching equation. No stability or reversal assumption is
used in this uniqueness theorem. -/
theorem fixed_point_unique (rate : ℝ≥0) (μ ν : Measure Trace)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = branch rate μ) (hν : ν = branch rate ν) : μ = ν := by
  have hCut (n : ℕ) : μ.restrict (small n) = ν.restrict (small n) := by
    induction n with
    | zero => simp [small]
    | succ n ih =>
      conv_lhs => rw [hμ]
      conv_rhs => rw [hν]
      exact branch_cutoff_congr rate μ ν n ih
  ext s hs
  have hCover : (⋃ n : ℕ, s ∩ small n) = s := by
    ext value
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨n, hn, _⟩; exact hn
    · intro hv
      exact ⟨value.1 + 1, hv, Nat.lt_succ_self value.1⟩
  have hMono : Monotone (fun n : ℕ => s ∩ small n) := by
    intro i j hij value hv
    exact ⟨hv.1, lt_of_lt_of_le hv.2 hij⟩
  rw [← hCover, hMono.measure_iUnion, hMono.measure_iUnion]
  congr 1
  funext n
  have hEq := congrArg (fun m : Measure Trace => m s) (hCut n)
  simpa only [Measure.restrict_apply hs] using hEq

/-- Full reversal invariance of the actual concrete busy-period trace law. -/
theorem concrete_reversal {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (concreteLaw (rate : ℝ)).map LCFSTraceTransform.reverse = concreteLaw (rate : ℝ) := by
  have := concreteLaw_probability hr
  exact fixed_point_unique rate _ _ (reversed_concrete_fixed_point hr hRate)
    (concreteLaw_fixed_point hr hRate)

end ButterflyQueues.LCFSTraceUniqueness
