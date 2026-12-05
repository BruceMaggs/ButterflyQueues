module
public import ButterflyQueues.SourceBinGeometry
public import Mathlib.MeasureTheory.Function.Floor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal ENNReal
noncomputable section

namespace ButterflyQueues.SourceIntervalPoisson
open SourceOccupiedBins SourceBinGeometry

def BoundaryFree (a : ℝ) (T : ℝ≥0) (events : Measure ℝ) : Prop :=
  ∀ N i : ℕ, events {grid a ((T : ℝ) / N) (i + 1)} = 0

def EventuallyExact (a : ℝ) (T : ℝ≥0) (events : Measure ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, events (Set.Ioc a (a + T)) =
    (occupiedCount N a ((T : ℝ) / N) events : ℝ≥0∞)

theorem measurableSet_boundaryFree (a : ℝ) (T : ℝ≥0) : MeasurableSet {events | BoundaryFree a T events} := by
  simp only [BoundaryFree, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun N => MeasurableSet.iInter (fun i =>
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton _)) measurable_const))

theorem measurableSet_eventuallyExact (a : ℝ) (T : ℝ≥0) : MeasurableSet {events | EventuallyExact a T events} := by
  have hEq (N : ℕ) : MeasurableSet {events : Measure ℝ | events (Set.Ioc a (a + T)) =
      (occupiedCount N a ((T : ℝ) / N) events : ℝ≥0∞)} :=
    measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioc)
      ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_occupiedCount N a _))
  simp only [EventuallyExact, eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro K
  apply MeasurableSet.iInter
  intro N
  exact MeasurableSet.iInter (fun _ : K ≤ N => hEq N)

theorem ae_eventually_exact {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, EventuallyExact a T events := by
  have hConditional : ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate,
      BoundaryFree a T events → EventuallyExact a T events := by
    refine EquilibriumExponential.ae_source_of_gap_property hr
      (fun events => BoundaryFree a T events → EventuallyExact a T events) ?_ ?_
    · convert (measurableSet_boundaryFree a T).compl.union (measurableSet_eventuallyExact a T) using 1
      ext events
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      exact imp_iff_not_or
    · filter_upwards [EquilibriumExponential.gaps_ae_positive hr,
        EquilibriumExponential.clock_ae_regular hr] with gaps hg hc
      intro phase hBoundary
      exact eventually_count_eq_occupied gaps hg hc.2.1 hc.2.2 phase a T hBoundary
  have hBoundary : ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, BoundaryFree a T events := by
    apply ae_all_iff.mpr
    intro N
    apply ae_all_iff.mpr
    intro i
    exact ExponentialIndependentIncrements.source_no_atom hr _
  filter_upwards [hConditional, hBoundary] with events hc hb
  exact hc hb

def count (a : ℝ) (T : ℝ≥0) (events : Measure ℝ) : ℕ := ⌊(events (Set.Ioc a (a + T))).toReal⌋₊

theorem measurable_count (a : ℝ) (T : ℝ≥0) : Measurable (count a T) :=
  Nat.measurable_floor.comp ((Measure.measurable_coe measurableSet_Ioc).ennreal_toReal)

theorem ae_eventually_count_eq {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate, ∀ᶠ N : ℕ in atTop,
      count a T events = occupiedCount N a ((T : ℝ) / N) events := by
  filter_upwards [ae_eventually_exact hr a T] with events he
  filter_upwards [he] with N hN
  unfold count
  rw [hN, ENNReal.toReal_natCast, Nat.floor_natCast]

theorem ae_count_cast {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ events ∂EquilibriumExponential.sourceLaw rate,
      (count a T events : ℝ≥0∞) = events (Set.Ioc a (a + T)) := by
  filter_upwards [ae_eventually_exact hr a T, ae_eventually_count_eq hr a T] with events he hc
  obtain ⟨N, hN, hC⟩ := (he.and hc).exists
  rw [hC]
  exact hN.symm

/-- The actual interval count has the Poisson mass function. The limit
identification uses almost-sure eventual equality with occupied-bin counts. -/
theorem count_mass {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) (k : ℕ) :
    (EquilibriumExponential.sourceLaw rate) {events | count a T events = k} =
      poissonMeasure (rate * T) {k} := by
  classical
  have := EquilibriumExponential.sourceLaw_probability rate
  let P := EquilibriumExponential.sourceLaw rate
  let A : Set (Measure ℝ) := {events | count a T events = k}
  let B : ℕ → Set (Measure ℝ) := fun N => {events | occupiedCount N a ((T : ℝ) / N) events = k}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_count a T) measurable_const
  have hB (N : ℕ) : MeasurableSet (B N) :=
    measurableSet_eq_fun (measurable_occupiedCount N a _) measurable_const
  let F : ℕ → Measure ℝ → ℝ := fun N => (B N).indicator (fun _ => 1)
  let f : Measure ℝ → ℝ := A.indicator (fun _ => 1)
  have hLimit : ∀ᵐ events ∂P, Tendsto (fun N => F N events) atTop (𝓝 (f events)) := by
    filter_upwards [ae_eventually_count_eq hr a T] with events he
    have hEq : (fun N => F N events) =ᶠ[atTop] fun _ => f events := by
      filter_upwards [he] with N hN
      dsimp [F, f, B, A]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hN]
    exact tendsto_const_nhds.congr' hEq.symm
  have hDCT := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : Measure ℝ => (1 : ℝ))
    (F := F) (f := f)
    (fun N => (measurable_const.indicator (hB N)).aestronglyMeasurable) (integrable_const 1)
    (fun N => Filter.Eventually.of_forall (fun events => by
      dsimp [F]
      by_cases hp : events ∈ B N <;> simp [hp])) hLimit
  have hInt (N : ℕ) : (∫ events, F N events ∂P) = P.real (B N) := by
    simp only [F, integral_indicator_const _ (hB N), smul_eq_mul, mul_one]
  have hIntTarget : (∫ events, f events ∂P) = P.real A := by
    simp only [f, integral_indicator_const _ hA, smul_eq_mul, mul_one]
  simp_rw [hInt, hIntTarget] at hDCT
  have hENN := (ENNReal.continuous_ofReal.tendsto _).comp hDCT
  have hReal (s : Set (Measure ℝ)) : ENNReal.ofReal (P.real s) = P s :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hProbability : Tendsto (fun N => P (B N)) atTop (𝓝 (P A)) := by
    simpa only [Function.comp_def, hReal] using hENN
  exact tendsto_nhds_unique hProbability (occupiedCount_mass_tendsto hr T a k)

/-- Poisson distribution of the integer count in any bounded half-open
interval of the actual time-stationary exponential source. -/
theorem count_law {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    HasLaw (count a T) (poissonMeasure (rate * T)) (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨(measurable_count a T).aemeasurable, Measure.ext_of_singleton (fun k => ?_)⟩
  rw [Measure.map_apply (measurable_count a T) (measurableSet_singleton k)]
  exact count_mass hr a T k

/-- The same count law in the measure-valued count representation used
by the final Poisson point-process interface. -/
theorem measure_count_law {rate : ℝ≥0} (hr : 0 < rate) (a : ℝ) (T : ℝ≥0) :
    HasLaw (fun events : Measure ℝ => events (Set.Ioc a (a + T)))
      ((poissonMeasure (rate * T)).map (fun n : ℕ => (n : ℝ≥0∞))) (EquilibriumExponential.sourceLaw rate) := by
  have hCast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  refine ⟨(Measure.measurable_coe measurableSet_Ioc).aemeasurable, ?_⟩
  rw [← (count_law hr a T).map_eq, Measure.map_map hCast (measurable_count a T)]
  apply Measure.map_congr
  filter_upwards [ae_count_cast hr a T] with events he
  exact he.symm
end ButterflyQueues.SourceIntervalPoisson
