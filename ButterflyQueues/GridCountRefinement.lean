module
public import ButterflyQueues.FiniteRealGrid
public import ButterflyQueues.PoissonPointLawRecovery
public import Mathlib.MeasureTheory.Constructions.Projective
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.GridCountRefinement
open SourceIntervalUnions
variable {ι : Type*} [Countable ι]

def counts {k : ℕ} (a b : Fin k → ℝ) (points : ι → Measure ℝ) (index : Fin k × ι) : ℝ≥0∞ :=
  points index.2 (Set.Ioc (a index.1) (b index.1))

theorem measurable_counts {k : ℕ} (a b : Fin k → ℝ) :
    Measurable (counts (ι := ι) a b) :=
  measurable_pi_iff.mpr (fun index =>
    (Measure.measurable_coe measurableSet_Ioc).comp (measurable_pi_apply index.2))

def code (points : ι → Measure ℝ) (index : ι × (ℚ × ℚ)) : ℝ≥0∞ :=
  RealRationalCounts.encode (points index.1) index.2

theorem measurable_code : Measurable (code (ι := ι)) :=
  measurable_pi_iff.mpr (fun index =>
    ((measurable_pi_apply index.2).comp RealRationalCounts.measurable_encode).comp
      (measurable_pi_apply index.1))

theorem sum_fin_indicator (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) (f : ℕ → ℝ≥0∞) :
    (∑ i : Fin N, if i.val ∈ S then f i.val else 0) = ∑ i ∈ S, f i := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n ∈ S then f n else 0) N]
  calc
    _ = ∑ i ∈ S, if i ∈ S then f i else 0 :=
      (Finset.sum_subset hS (fun i hi hn => ite_eq_right hn)).symm
    _ = _ := Finset.sum_congr rfl (fun i hi => ite_eq_left hi)

/-- Every finite collection of possibly overlapping rational interval
counts is a measurable function of a single finite disjoint grid count
vector. The identity holds for arbitrary measures, including infinite ones. -/
theorem projection_refinement (S : Finset (ι × (ℚ × ℚ))) :
    ∃ (N : ℕ) (a b : Fin N → ℝ),
      (∀ j, a j ≤ b j) ∧ Pairwise (fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j))) ∧
      ∃ F : ((Fin N × ι) → ℝ≥0∞) → (S → ℝ≥0∞), Measurable F ∧
        ∀ points, S.restrict (code points) = F (counts a b points) := by
  classical
  let pieces (entry : S) : Finset (ℝ × ℝ) := {((entry.val.2.1 : ℝ), (entry.val.2.2 : ℝ))}
  obtain ⟨g, hg, G, hG, _⟩ := FiniteRealGrid.common_grid pieces
  let U := Finset.univ.biUnion G
  let N := U.sup id + 1
  have hBound (entry : S) (n : ℕ) (hn : n ∈ G entry) : n < N := by
    have hMem : n ∈ U := Finset.mem_biUnion.mpr ⟨entry, Finset.mem_univ _, hn⟩
    have hLe := Finset.le_sup (f := id) hMem
    dsimp only [id_eq] at hLe
    exact Nat.lt_succ_of_le hLe
  let a (j : Fin N) := g j.val
  let b (j : Fin N) := g (j.val + 1)
  let F (values : (Fin N × ι) → ℝ≥0∞) (entry : S) :=
    ∑ n : Fin N, if n.val ∈ G entry then values (n, entry.val.1) else 0
  refine ⟨N, a, b, fun j => hg (Nat.le_succ j.val), ?_, F, ?_, ?_⟩
  · intro i j hij
    exact cells_disjoint hg (fun h => hij (Fin.ext h))
  · apply measurable_pi_iff.mpr
    intro entry
    exact Finset.measurable_sum _ (fun n _ => by
      by_cases hn : n.val ∈ G entry
      · simpa only [F, hn, ite_true] using (measurable_pi_apply (n, entry.val.1))
      · simpa only [F, hn, ite_false] using (measurable_const : Measurable (fun _ : (Fin N × ι) → ℝ≥0∞ => (0 : ℝ≥0∞))))
  · intro points
    funext entry
    have hRegion : region g (G entry) = Set.Ioc (entry.val.2.1 : ℝ) (entry.val.2.2 : ℝ) := by
      simpa only [pieces, Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using hG entry
    change points entry.val.1 (Set.Ioc (entry.val.2.1 : ℝ) (entry.val.2.2 : ℝ)) = _
    rw [← hRegion, region, measure_biUnion_finset
      (fun i _ j _ hij => cells_disjoint hg hij) (fun _ _ => measurableSet_Ioc)]
    exact (sum_fin_indicator N (G entry)
      (fun n hn => Finset.mem_range.mpr (hBound entry n hn))
      (fun n => points entry.val.1 (cell g n))).symm

theorem code_law_eq (P Q : Measure (ι → Measure ℝ)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hCounts : ∀ (k : ℕ) (a b : Fin k → ℝ), (∀ j, a j ≤ b j) →
      Pairwise (fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j))) →
      P.map (counts a b) = Q.map (counts a b)) : P.map code = Q.map code := by
  classical
  refine IsProjectiveLimit.unique
    (P := fun S : Finset (ι × (ℚ × ℚ)) => (P.map code).map S.restrict) (fun _ => rfl) ?_
  intro S
  obtain ⟨N, a, b, hLe, hDisj, F, hF, hPoint⟩ := projection_refinement S
  have hFunction : S.restrict ∘ code = F ∘ counts a b := funext hPoint
  have hMap (R : Measure (ι → Measure ℝ)) :
      (R.map code).map S.restrict = (R.map (counts a b)).map F := by
    rw [Measure.map_map (by fun_prop) measurable_code,
      Measure.map_map hF (measurable_counts a b), hFunction]
  exact (hMap Q).trans
    ((congrArg (fun R => R.map F) (hCounts N a b hLe hDisj).symm).trans (hMap P).symm)

theorem family_code_law_eq (P Q : Measure (ι → Measure ℝ)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hCounts : ∀ (k : ℕ) (a b : Fin k → ℝ), (∀ j, a j ≤ b j) →
      Pairwise (fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j))) →
      P.map (counts a b) = Q.map (counts a b)) :
    P.map PoissonPointLawRecovery.encodeFamily = Q.map PoissonPointLawRecovery.encodeFamily := by
  let curry (flat : (ι × (ℚ × ℚ)) → ℝ≥0∞) (i : ι) (ab : ℚ × ℚ) := flat (i, ab)
  have hCurry : Measurable curry :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun ab => measurable_pi_apply (i, ab)))
  have h := congrArg (fun R => R.map curry) (code_law_eq P Q hCounts)
  rw [Measure.map_map hCurry measurable_code, Measure.map_map hCurry measurable_code] at h
  exact h

/-- Disjoint bounded-interval joint count laws identify the entire joint
law of independent Poisson processes, including zero-rate coordinates.
No Poisson or local-finiteness premise is imposed on the competing law. -/
theorem source_law_eq (P : Measure (ι → Measure ℝ)) [IsFiniteMeasure P] (rates : ι → ℝ≥0)
    (hCounts : ∀ (k : ℕ) (a b : Fin k → ℝ), (∀ j, a j ≤ b j) →
      Pairwise (fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j))) →
      P.map (counts a b) =
        (Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i))).map (counts a b)) :
    P = Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i)) := by
  letI : ∀ i, IsProbabilityMeasure (EquilibriumExponential.sourceLaw (rates i)) :=
    fun i => EquilibriumExponential.sourceLaw_probability (rates i)
  exact PoissonPointLawRecovery.family_source_law_eq P rates (family_code_law_eq P _ hCounts)
end ButterflyQueues.GridCountRefinement
