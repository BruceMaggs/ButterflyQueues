module
public import ButterflyQueues.GroupedPoissonCounts
public import ButterflyQueues.PoissonSourceFamilyCounts
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonMergeFamily
variable {I J : Type*} [Fintype I] [Fintype J]

def merge (G : J → Finset I) (points : I → Measure ℝ) (j : J) : Measure ℝ :=
  ∑ i ∈ G j, points i

theorem merge_apply (G : J → Finset I) (points : I → Measure ℝ) (j : J) (region : Set ℝ) :
    merge G points j region = ∑ i ∈ G j, points i region := by
  simp only [merge, FunLike.coe_sum, Finset.sum_apply]

theorem measurable_merge (G : J → Finset I) : Measurable (merge G) := by
  apply measurable_pi_iff.mpr
  intro j
  apply Measure.measurable_of_measurable_coe
  intro region hRegion
  simp only [merge_apply]
  exact Finset.measurable_sum _ (fun i _ => (Measure.measurable_coe hRegion).comp (measurable_pi_apply i))

def block {k : ℕ} (G : J → Finset I) (index : Fin k × J) : Finset (Fin k × I) := by
  classical
  exact (G index.2).image (fun i => (index.1, i))

theorem blocks_disjoint {k : ℕ} (G : J → Finset I)
    (hG : Pairwise (fun i j => Disjoint (G i) (G j))) :
    Pairwise (fun c d : Fin k × J => Disjoint (block G c) (block G d)) := by
  classical
  intro c d hcd
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_image.mp hy
  have hWindow : c.1 = d.1 := (congrArg Prod.fst hxi).trans (congrArg Prod.fst hxj).symm
  have hNode : c.2 ≠ d.2 := fun h => hcd (Prod.ext hWindow h)
  have hIndex : i = j := (congrArg Prod.snd hxi).trans (congrArg Prod.snd hxj).symm
  rw [← hIndex] at hj
  exact Finset.disjoint_left.mp (hG hNode) hi hj

theorem block_sum {k : ℕ} (G : J → Finset I) (index : Fin k × J) (f : (Fin k × I) → ℝ≥0∞) :
    (∑ q ∈ block G index, f q) = ∑ i ∈ G index.2, f (index.1, i) := by
  classical
  rw [block, Finset.sum_image]
  intro i hi j hj h
  exact congrArg Prod.snd h

/-- Independent Poisson source measures remain jointly independent
Poisson measures after merging disjoint finite groups of streams.
This is a full point-measure law, and zero rates and empty groups are allowed. -/
theorem joint_law (rates : I → ℝ≥0) (G : J → Finset I)
    (hG : Pairwise (fun j k => Disjoint (G j) (G k))) :
    (Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i))).map (merge G) =
      Measure.infinitePi (fun j => EquilibriumExponential.sourceLaw (∑ i ∈ G j, rates i)) := by
  classical
  letI : ∀ i, IsProbabilityMeasure (EquilibriumExponential.sourceLaw (rates i)) :=
    fun i => EquilibriumExponential.sourceLaw_probability (rates i)
  let P := Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i))
  apply GridCountRefinement.source_law_eq _ (fun j => ∑ i ∈ G j, rates i)
  intro k a b hLe hDisj
  let r (index : Fin k × I) := rates index.2 * (volume (Set.Ioc (a index.1) (b index.1))).toNNReal
  let ν (index : Fin k × I) := (poissonMeasure (r index)).map (fun n : ℕ => (n : ℝ≥0∞))
  have hJoint : HasLaw (GridCountRefinement.counts a b) (Measure.pi ν) P :=
    ⟨(GridCountRefinement.measurable_counts a b).aemeasurable,
      PoissonSourceFamilyCounts.joint_law rates a b hDisj⟩
  have hMarg (index : Fin k × I) : HasLaw
      (fun points : I → Measure ℝ => GridCountRefinement.counts a b points index) (ν index) P :=
    (measurePreserving_eval (μ := ν) index).comp_hasLaw hJoint
  have hInd := (iIndepFun_iff_hasLaw_pi_pi hMarg).mpr hJoint
  have hMeas (index : Fin k × I) :
      Measurable (fun points : I → Measure ℝ => GridCountRefinement.counts a b points index) :=
    (measurable_pi_apply index).comp (GridCountRefinement.measurable_counts a b)
  have hGrouped := GroupedPoissonCounts.joint_law hInd hMeas hMarg (block (k := k) G) (blocks_disjoint G hG)
  have hFunction : (fun points : I → Measure ℝ => fun index : Fin k × J =>
      ∑ q ∈ block G index, GridCountRefinement.counts a b points q) =
      GridCountRefinement.counts a b ∘ merge G := by
    funext points index
    rw [block_sum]
    exact (merge_apply G points index.2 (Set.Ioc (a index.1) (b index.1))).symm
  have hRate (index : Fin k × J) : (∑ q ∈ block G index, r q) =
      (∑ i ∈ G index.2, rates i) * (volume (Set.Ioc (a index.1) (b index.1))).toNNReal := by
    rw [block, Finset.sum_image]
    · dsimp only [r]
      rw [Finset.sum_mul]
    · intro i hi j hj h
      exact congrArg Prod.snd h
  rw [hFunction] at hGrouped
  simp_rw [hRate] at hGrouped
  rw [Measure.map_map (GridCountRefinement.measurable_counts a b) (measurable_merge G), hGrouped,
    PoissonSourceFamilyCounts.joint_law (fun j => ∑ i ∈ G j, rates i) a b hDisj]
end ButterflyQueues.PoissonMergeFamily
