module
public import ButterflyQueues.IndependentGroups

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.SourceIntervalUnions

def cell (grid : ℕ → ℝ) (n : ℕ) : Set ℝ := Set.Ioc (grid n) (grid (n + 1))
def region (grid : ℕ → ℝ) (S : Finset ℕ) : Set ℝ := ⋃ i ∈ S, cell grid i

theorem cells_disjoint {grid : ℕ → ℝ} (hGrid : Monotone grid) : Pairwise (fun i j => Disjoint (cell grid i) (cell grid j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hx.2.trans (hGrid (Nat.succ_le_of_lt h)))) hy.1
  · exact (not_lt_of_ge (hy.2.trans (hGrid (Nat.succ_le_of_lt h)))) hx.1

theorem measurableSet_region (grid : ℕ → ℝ) (S : Finset ℕ) : MeasurableSet (region grid S) :=
  MeasurableSet.biUnion S.countable_toSet (fun _ _ => measurableSet_Ioc)

theorem volume_cell_ne_top (grid : ℕ → ℝ) (i : ℕ) : volume (cell grid i) ≠ ⊤ := by
  rw [cell, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

theorem region_rate {grid : ℕ → ℝ} (hGrid : Monotone grid) (rate : ℝ≥0) (S : Finset ℕ) :
    rate * (volume (region grid S)).toNNReal = ∑ i ∈ S, rate * (volume (cell grid i)).toNNReal := by
  rw [region, measure_biUnion_finset (fun i _ j _ hij => cells_disjoint hGrid hij)
    (fun _ _ => measurableSet_Ioc), ENNReal.toNNReal_sum (fun i _ => volume_cell_ne_top grid i),
    Finset.mul_sum]

/-- Actual source counts in every finite union of ordered grid cells
have the Poisson law with parameter equal to rate times the union's volume. -/
theorem count_law {rate : ℝ≥0} (hr : 0 < rate) (grid : ℕ → ℝ) (hGrid : Monotone grid) (S : Finset ℕ) :
    HasLaw (fun events : Measure ℝ => events (region grid S))
      ((poissonMeasure (rate * (volume (region grid S)).toNNReal)).map
        (fun n : ℕ => (n : ℝ≥0∞))) (EquilibriumExponential.sourceLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  rw [region_rate hGrid]
  exact PoissonFiniteSums.union_law (SourcePoissonIntervals.counts_independent hr grid hGrid)
    (fun _ => Measure.measurable_coe measurableSet_Ioc)
    (fun i => SourcePoissonIntervals.interval_count_law hr _ _ (hGrid (Nat.le_succ i))) S
    (fun i _ j _ hij => cells_disjoint hGrid hij) (fun _ _ => measurableSet_Ioc)


/-- Disjoint groups of cells yield mutually independent region counts. -/
theorem counts_independent {J : Type*} {rate : ℝ≥0} (hr : 0 < rate)
    (grid : ℕ → ℝ) (hGrid : Monotone grid) (G : J → Finset ℕ)
    (hG : Pairwise (fun j k => Disjoint (G j) (G k))) :
    iIndepFun (fun j => fun events : Measure ℝ => events (region grid (G j)))
      (EquilibriumExponential.sourceLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have h := IndependentGroups.grouped (SourcePoissonIntervals.counts_independent hr grid hGrid)
    (fun _ => Measure.measurable_coe measurableSet_Ioc) G hG
    (fun j (u : (i : G j) → ℝ≥0∞) => ∑ i, u i)
    (fun _ => Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _))
  have hEq : (fun j => fun events : Measure ℝ => events (region grid (G j))) =
      (fun j => fun events : Measure ℝ => ∑ i : G j, events (cell grid i)) := by
    funext j events
    rw [region, measure_biUnion_finset (fun i _ j _ hij => cells_disjoint hGrid hij)
      (fun _ _ => measurableSet_Ioc)]
    exact (Finset.sum_coe_sort (G j) (fun i => events (cell grid i))).symm
  rw [hEq]
  exact h

/-- Full joint Poisson count law on disjoint unions of cells from a
common grid. The union regions can have gaps and need not be ordered. -/
theorem joint_count_law {rate : ℝ≥0} (hr : 0 < rate)
    (grid : ℕ → ℝ) (hGrid : Monotone grid) (k : ℕ) (G : Fin k → Finset ℕ)
    (hG : Pairwise (fun j l => Disjoint (G j) (G l))) :
    HasLaw (fun events : Measure ℝ => fun j : Fin k => events (region grid (G j)))
      (PoissonDeparture.jointCountLaw rate (fun j => region grid (G j)))
      (EquilibriumExponential.sourceLaw rate) := by
  have hi := counts_independent hr grid hGrid G hG
  have hm (j : Fin k) : Measurable (fun events : Measure ℝ => events (region grid (G j))) :=
    Measure.measurable_coe (measurableSet_region grid (G j))
  refine ⟨(measurable_pi_iff.mpr hm).aemeasurable, ?_⟩
  rw [hi.map_fun_eq_infinitePi_map hm]
  unfold PoissonDeparture.jointCountLaw
  congr 1
  funext j
  exact (count_law hr grid hGrid (G j)).map_eq
end ButterflyQueues.SourceIntervalUnions
