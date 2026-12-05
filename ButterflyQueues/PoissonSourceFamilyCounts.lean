module
public import ButterflyQueues.GridCountRefinement
public import ButterflyQueues.SourcePoissonProcess
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonSourceFamilyCounts
variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- The actual joint count law of an independent family of Poisson
source measures, allowing different and zero rates. -/
theorem joint_law (rates : ι → ℝ≥0) (a b : Fin k → ℝ)
    (hDisj : Pairwise (fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j)))) :
    (Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i))).map
      (GridCountRefinement.counts a b) =
      Measure.pi (fun index : Fin k × ι =>
        (poissonMeasure (rates index.2 * (volume (Set.Ioc (a index.1) (b index.1))).toNNReal)).map
          (fun n : ℕ => (n : ℝ≥0∞))) := by
  letI : ∀ i, IsProbabilityMeasure (EquilibriumExponential.sourceLaw (rates i)) :=
    fun i => EquilibriumExponential.sourceLaw_probability (rates i)
  let ν (i : ι) (j : Fin k) :=
    (poissonMeasure (rates i * (volume (Set.Ioc (a j) (b j))).toNNReal)).map
      (fun n : ℕ => (n : ℝ≥0∞))
  let Q := Measure.infinitePi (fun i => EquilibriumExponential.sourceLaw (rates i))
  have hJoint (i : ι) : HasLaw (fun points : Measure ℝ => fun j : Fin k => points (Set.Ioc (a j) (b j)))
      (Measure.infinitePi (ν i)) (EquilibriumExponential.sourceLaw (rates i)) :=
    (SourcePoissonProcess.isPoisson (rates i)).joint_counts k
      (fun j => Set.Ioc (a j) (b j)) (fun _ => measurableSet_Ioc) hDisj
      (fun _ => by simp [Real.volume_Ioc])
  have hEval (i : ι) : MeasurePreserving (fun points : ι → Measure ℝ => points i) Q
      (EquilibriumExponential.sourceLaw (rates i)) :=
    measurePreserving_eval_infinitePi _ i
  have hMarg (i : ι) (j : Fin k) : HasLaw (fun points : ι → Measure ℝ => points i (Set.Ioc (a j) (b j)))
      (ν i j) Q :=
    ((measurePreserving_eval_infinitePi (ν i) j).comp_hasLaw (hJoint i)).comp (hEval i).hasLaw
  have hWithin (i : ι) : iIndepFun (fun j points => points i (Set.Ioc (a j) (b j))) Q :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (hMarg i)
      (measurable_pi_iff.mpr (fun _ =>
        (Measure.measurable_coe measurableSet_Ioc).comp (measurable_pi_apply i))).aemeasurable).mpr
      ((hJoint i).comp (hEval i).hasLaw)
  have hAcross : iIndepFun (fun i (points : ι → Measure ℝ) =>
      fun j : Fin k => points i (Set.Ioc (a j) (b j))) Q :=
    iIndepFun_infinitePi (fun i => measurable_pi_iff.mpr
      (fun j => (Measure.measurable_coe (measurableSet_Ioc (a := a j) (b := b j)))))
  have hAll := iIndepFun_uncurry'
    (fun i j => (Measure.measurable_coe measurableSet_Ioc).comp (measurable_pi_apply i)) hAcross hWithin
  have hSwapped := hAll.precomp (Equiv.prodComm (Fin k) ι).injective
  exact (hSwapped.hasLaw_pi (fun index : Fin k × ι => hMarg index.2 index.1)).map_eq
end ButterflyQueues.PoissonSourceFamilyCounts
