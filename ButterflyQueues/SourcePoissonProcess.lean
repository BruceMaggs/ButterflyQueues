module
public import ButterflyQueues.PoissonVectorLimits

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section

namespace ButterflyQueues.SourcePoissonProcess

/-- Full independent Poisson joint-count law on arbitrary disjoint
finite-volume Borel regions of the actual equilibrium source. -/
theorem joint_count_law {rate : ℝ≥0} (hr : 0 < rate) (k : ℕ) (s : Fin k → Set ℝ)
    (hs : ∀ j, MeasurableSet (s j)) (hDisj : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hFin : ∀ j, volume (s j) ≠ ⊤) :
    HasLaw (fun events : Measure ℝ => fun j => events (s j))
      (PoissonDeparture.jointCountLaw rate s) (EquilibriumExponential.sourceLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  obtain ⟨t, ht, htDisj, hVol, hEq⟩ :=
    DisjointRegionApproximation.exists_source_sequence hr s hs hFin hDisj
  apply PoissonVectorLimits.of_ae_eventually_eq (EquilibriumExponential.sourceLaw rate)
    (fun n events j => events (t n j)) (fun events j => events (s j))
    (fun n => measurable_pi_iff.mpr (fun j => Measure.measurable_coe (RealIntervalRing.measurable_of_mem (ht n j))))
    (measurable_pi_iff.mpr (fun j => Measure.measurable_coe (hs j)))
    (fun n j => rate * (volume (t n j)).toNNReal) (fun j => rate * (volume (s j)).toNNReal)
    (fun n => FiniteRealGrid.ring_joint_count_law hr k (t n) (ht n) (htDisj n))
  · intro j
    exact tendsto_const_nhds.mul ((ENNReal.tendsto_toNNReal (hFin j)).comp (hVol j))
  · filter_upwards [hEq] with events hp
    filter_upwards [hp] with n hn
    exact funext hn

/-- The concrete stationary source is a Poisson point process, with the
full all-Borel independent-count contract, including rate zero. -/
theorem isPoisson (rate : ℝ≥0) :
    PoissonDeparture.IsPoisson (id : Measure ℝ → Measure ℝ) rate (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨measurable_id, ?_⟩
  intro k s hs hDisj hFin
  by_cases hZero : rate = 0
  · subst rate
    refine ⟨(measurable_pi_iff.mpr (fun j => Measure.measurable_coe (hs j))).aemeasurable, ?_⟩
    simp [EquilibriumExponential.sourceLaw, PoissonDeparture.jointCountLaw,
      PoissonFiniteSums.poisson_zero, Measure.map_dirac, Measure.infinitePi_dirac,
      Measure.map_dirac' (measurable_pi_iff.mpr (fun j => Measure.measurable_coe (hs j)))]
  · exact joint_count_law (pos_iff_ne_zero.mpr hZero) k s hs hDisj hFin

/-- Poisson departures of the actual source-driven stationary LCFS-PR
queue, proved without assuming an input count-law identification. -/
theorem lcfs_departures {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson LCFSCycles.departureProcess rate (LCFSSourcePaths.law rate) := by
  exact (isPoisson rate).precomp LCFSCycles.departureProcess
    ⟨LCFSCycles.measurable_departureProcess, ExponentialSourceReversal.lcfs_departure_source_law hr hRate⟩

end ButterflyQueues.SourcePoissonProcess
