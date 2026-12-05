module
public import ButterflyQueues.SourceIntervalPoisson

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.SourcePoissonIntervals

/-- Mutual independence also holds for the half-open interval counts used
in the point-process interface; endpoint changes are justified almost surely. -/
theorem counts_independent {rate : ℝ≥0} (hr : 0 < rate) (grid : ℕ → ℝ) (hGrid : Monotone grid) :
    iIndepFun (fun n => fun events : Measure ℝ => events (Set.Ioc (grid n) (grid (n + 1))))
      (EquilibriumExponential.sourceLaw rate) := by
  have hEq : ∀ n, (fun events : Measure ℝ => events (OrderedSourceCounts.window grid n))
      =ᵐ[EquilibriumExponential.sourceLaw rate] fun events => events (Set.Ioc (grid n) (grid (n + 1))) := by
    intro n
    filter_upwards [ExponentialIndependentIncrements.source_no_atom hr (grid (n + 1))] with events hp
    exact measure_congr (Ioo_ae_eq_Ioc' hp)
  exact (iIndepFun_congr hEq).mp (OrderedSourceCounts.counts_independent hr grid hGrid)

theorem interval_count_law {rate : ℝ≥0} (hr : 0 < rate) (a b : ℝ) (hab : a ≤ b) :
    HasLaw (fun events : Measure ℝ => events (Set.Ioc a b))
      ((poissonMeasure (rate * (volume (Set.Ioc a b)).toNNReal)).map
        (fun n : ℕ => (n : ℝ≥0∞))) (EquilibriumExponential.sourceLaw rate) := by
  have hEnd : a + (Real.toNNReal (b - a) : ℝ) = b := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    ring
  have h := SourceIntervalPoisson.measure_count_law hr a (Real.toNNReal (b - a))
  rw [hEnd] at h
  simpa only [Real.volume_Ioc, ENNReal.ofReal, ENNReal.toNNReal_coe] using h

/-- The complete independent Poisson joint-count law for every finite
ordered grid, not merely the individual count marginals. -/
theorem joint_count_law {rate : ℝ≥0} (hr : 0 < rate) (grid : ℕ → ℝ) (hGrid : Monotone grid) (k : ℕ) :
    HasLaw (fun events : Measure ℝ => fun i : Fin k => events (Set.Ioc (grid i.val) (grid (i.val + 1))))
      (PoissonDeparture.jointCountLaw rate (fun i : Fin k => Set.Ioc (grid i.val) (grid (i.val + 1))))
      (EquilibriumExponential.sourceLaw rate) := by
  have hi := (counts_independent hr grid hGrid).precomp (Fin.val_injective (n := k))
  have hm (i : Fin k) : Measurable (fun events : Measure ℝ => events (Set.Ioc (grid i.val) (grid (i.val + 1)))) :=
    Measure.measurable_coe measurableSet_Ioc
  refine ⟨(measurable_pi_iff.mpr hm).aemeasurable, ?_⟩
  rw [hi.map_fun_eq_infinitePi_map hm]
  unfold PoissonDeparture.jointCountLaw
  congr 1
  funext i
  exact (interval_count_law hr _ _ (hGrid (Nat.le_succ i.val))).map_eq

/-- The generic marked-cloud identity gives the first moment of a Poisson
count without a separate summability assumption. -/
theorem poisson_count_mean (r : ℝ≥0) :
    (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r) = (r : ℝ≥0∞) := by
  have h := LCFSConcreteMoment.poisson_sum r (Measure.dirac ()) (fun _ : Unit => (1 : ℝ≥0∞)) measurable_const
  have : IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => (Measure.dirac () : Measure Unit))) := inferInstance
  have hp : MeasurePreserving (Prod.fst : ℕ × (ℕ → Unit) → ℕ)
      (PoissonCloud.law r (Measure.dirac ())) (poissonMeasure r) := measurePreserving_fst
  have hCast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  rw [← hp.map_eq, lintegral_map hCast measurable_fst]
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_coe_nnreal] using h

theorem interval_count_mean {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    (∫⁻ events : Measure ℝ, events (Set.Ioc a (a + T)) ∂EquilibriumExponential.sourceLaw rate) =
      (rate * T : ℝ≥0∞) := by
  calc
    _ = ∫⁻ events : Measure ℝ, (SourceIntervalPoisson.count a T events : ℝ≥0∞)
        ∂EquilibriumExponential.sourceLaw rate := by
      apply lintegral_congr_ae
      filter_upwards [SourceIntervalPoisson.ae_count_cast hr a T] with events hp
      exact hp.symm
    _ = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure (rate * T) :=
      (SourceIntervalPoisson.count_law hr a T).lintegral_comp (measurable_of_countable _).aemeasurable
    _ = _ := by simpa only [ENNReal.coe_mul] using poisson_count_mean (rate * T)

end ButterflyQueues.SourcePoissonIntervals
