module
public import ButterflyQueues.StationarySwitchMeans
public import ButterflyQueues.BoundarySwitchMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.CanonicalFifoButterfly
open Butterfly TailCoupling

/-- A concrete stationary workload state, retaining its probability
space. The constructors below use the proved FIFO network processes. -/
structure System (d : ℕ) where
  Sample : Type
  [space : MeasurableSpace Sample]
  measure : Measure Sample
  probability : IsProbabilityMeasure measure
  state : ℝ → Sample → Arc d → ℝ
  measurable_state : ∀ t, Measurable (state t)
  nonnegative : ∀ t sample arc, 0 ≤ state t sample arc
  stationary : ∀ t, IdentDistrib (state t) (state 0) measure measure

attribute [instance] System.space System.probability

def interior (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : System (k + 1) where
  Sample := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.Sample
  measure := (NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure
  probability := inferInstance
  state := JointStationaryNetwork.snapshot (NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference
  measurable_state := JointStationaryNetwork.measurable_snapshot _
  nonnegative _ _ _ := ENNReal.toReal_nonneg
  stationary := JointStationaryNetwork.snapshot_identDistrib _

def boundary (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (active : Bool) : System (k + 1) where
  Sample := StationaryFirstMerge.Configuration (k + 1)
  measure := StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active)
  probability := StationaryFirstMerge.law_probability (k + 1) hr _
  state := BoundarySnapshot.snapshot active
  measurable_state := BoundarySnapshot.measurable_snapshot active
  nonnegative _ _ _ := ENNReal.toReal_nonneg
  stationary := BoundarySnapshot.snapshot_identDistrib hr active

/-- The zero-rate external sources are actual empty Poisson measures;
the original independent routing array is retained in the sample. -/
def zero (k : ℕ) (p : unitInterval) : System (k + 1) where
  Sample := (Address (k + 1) → Measure ℝ) × (Fin (k + 1) → Marks (k + 1))
  measure := (Measure.infinitePi (fun _ : Address (k + 1) => EquilibriumExponential.sourceLaw 0)).prod
    (RatedButterfly.routingLaw (k + 1) p)
  probability := by
    have := EquilibriumExponential.sourceLaw_probability 0
    infer_instance
  state _ _ _ := 0
  measurable_state _ := measurable_const
  nonnegative _ _ _ := le_rfl
  stationary _ := IdentDistrib.refl measurable_const.aemeasurable

/-- Physical unit-job FIFO count, including the job in service in each
output queue, obtained from the constructed real-time workloads. -/
def population {d : ℕ} (M : System d) (j : Fin d) (v : Address d) (sample : M.Sample) : ENNReal :=
  (⌈M.state 0 sample (j, (v, false))⌉₊ : ENNReal) + (⌈M.state 0 sample (j, (v, true))⌉₊ : ENNReal)

def expected {d : ℕ} (M : System d) (j : Fin d) (v : Address d) : ENNReal :=
  ∫⁻ sample, population M j v sample ∂M.measure

theorem expected_interior (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (interior k hr hp hp' hLoad) j v = StationarySwitchMeans.nodeMean k hr hp hp' hLoad j v := rfl

theorem expected_boundary (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (boundary k hr hRate active) j v = BoundarySwitchMean.nodeMean k rate active j v := by
  cases active
  · rfl
  · apply lintegral_congr
    intro cfg
    exact add_comm _ _

theorem expected_zero (k : ℕ) (p : unitInterval) (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (zero k p) j v = 0 := by simp [expected, population, zero]

/-- The canonical stationary FIFO butterfly uses the interior coupling,
the proved deterministic-path construction, or the genuine empty system
as dictated by its original parameters. -/
def canonical (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) : System (k + 1) := by
  classical
  by_cases hz : rate = 0
  · exact zero k p
  · have hr : 0 < rate := pos_iff_ne_zero.mpr hz
    by_cases hp0 : p = 0
    · exact boundary k hr (by simpa [hp0] using hLoad) false
    · by_cases hp1 : p = 1
      · exact boundary k hr (by simpa [hp1] using hLoad) true
      · have hp : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (by
          intro h
          exact hp0 (Subtype.ext h.symm))
        have hp' : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 (by
          intro h
          exact hp1 (Subtype.ext h))
        exact interior k hr hp hp' hLoad

/-- The stationary expected total queue population at every switch of
the concrete FIFO butterfly, under the original load condition. All
zero-rate and deterministic-routing boundary cases are included. -/
theorem queue_size_bound (k : ℕ) (rate : NNReal) (p : unitInterval)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (canonical k rate p hLoad) j v ≤ ENNReal.ofReal
      (((rate : ℝ) * (p : ℝ)) / (1 - (rate : ℝ) * (p : ℝ)) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  classical
  unfold canonical
  split_ifs with hz hp0 hp1
  · rw [expected_zero]
    exact zero_le
  · rw [expected_boundary]
    subst p
    have h := BoundarySwitchMean.queue_size_bound k (pos_iff_ne_zero.mpr hz) false
      (by simpa [BoundaryInputs.routingParameter] using hLoad) j v
    simpa [BoundaryInputs.routingParameter] using h
  · rw [expected_boundary]
    subst p
    have h := BoundarySwitchMean.queue_size_bound k (pos_iff_ne_zero.mpr hz) true
      (by simpa [BoundaryInputs.routingParameter] using hLoad) j v
    simpa [BoundaryInputs.routingParameter] using h
  · rw [expected_interior]
    exact StationarySwitchMeans.queue_size_bound_interior k _ _ _ hLoad j v
end ButterflyQueues.CanonicalFifoButterfly
