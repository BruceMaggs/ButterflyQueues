module
public import ButterflyQueues.MeasureExhaustionLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSStationaryIdentification
open PacketFuture LCFSBusyRegeneration

abbrev Paths := Measure (ℝ × ℝ)

def sourceFutureLaw (rate : ℝ≥0) : Measure Paths := (LCFSSourcePaths.law rate).map cut
def cycleFutureLaw (rate : ℝ≥0) : Measure Paths := (LCFSConcreteCycles.pathLaw rate).map cut

theorem source_observedFuture_preserving {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    MeasurePreserving (fun pair => LCFSSourceFuture.observedFuture (pair, t))
      (PoissonOriginCalibration.samplingLaw rate) (sourceFutureLaw rate) := by
  have hObserve : MeasurePreserving LCFSSourcePaths.records
      (PoissonOriginCalibration.samplingLaw rate) (LCFSSourcePaths.law rate) :=
    ⟨LCFSSourcePaths.measurable_records, LCFSSourcePaths.samplingLaw_map_records rate⟩
  have hCut : MeasurePreserving cut (LCFSSourcePaths.law rate) (sourceFutureLaw rate) :=
    ⟨measurable_cut, rfl⟩
  convert hCut.comp ((LCFSSourcePaths.law_stationary hr t).comp hObserve) using 1
  funext pair
  exact congrArg cut (LCFSSourcePaths.records_phase pair.1 pair.2 t)

theorem cycle_observedFuture_preserving {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    MeasurePreserving (fun pair => LCFSCycleFuture.observedFuture (pair, t))
      (LCFSConcreteCycles.sampleLaw rate) (cycleFutureLaw rate) := by
  have hObserve : MeasurePreserving LCFSConcreteCycles.observe
      (LCFSConcreteCycles.sampleLaw rate) (LCFSConcreteCycles.pathLaw rate) :=
    ⟨LCFSConcreteCycles.measurable_observe, rfl⟩
  have hCut : MeasurePreserving cut (LCFSConcreteCycles.pathLaw rate) (cycleFutureLaw rate) :=
    ⟨measurable_cut, rfl⟩
  convert hCut.comp ((LCFSConcreteCycles.pathLaw_stationary hr t).comp hObserve) using 1
  funext pair
  exact congrArg cut (LCFSConcreteCycles.observe_phase pair.1 pair.2 t)

/-- The two stationary constructions have equal expectations for every
bounded measurable observation of the entire future packet path. -/
theorem bounded_future_integral_eq {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (f : Paths → ℝ) (hf : Measurable f) (hBound : ∀ path, ‖f path‖ ≤ 1) :
    (∫ path, f path ∂sourceFutureLaw rate) = ∫ path, f path ∂cycleFutureLaw rate := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have := LCFSConcreteCycles.sampleLaw_probability hr hRate
  let ρ := Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))
  have hSource := StationaryRootSampling.rooted_average_tendsto
    (PoissonOriginCalibration.samplingLaw rate) ρ
    (fun pair => f (LCFSSourceFuture.observedFuture pair))
    (hf.comp LCFSSourceFuture.measurable_observedFuture) (fun _ _ => hBound _)
    (∫ path, f path ∂sourceFutureLaw rate)
    (fun t => LCFSBusyMean.integral_of_preserving (source_observedFuture_preserving hr t) hf)
    LCFSSourceFuture.rootTime LCFSSourceFuture.measurable_rootTime
    LCFSSourceRootSampling.nextRootCycles (LCFSSourceRootSampling.nextRootCycles_preserving hr hRate)
    (fun pair => f (view pair)) (hf.comp measurable_view) (by
      filter_upwards [LCFSSourceFuture.ae_root_future_match hr hRate] with pair hp
      intro t ht
      exact congrArg f (hp t ht))
  have hCycle := StationaryRootSampling.rooted_average_tendsto
    (LCFSConcreteCycles.sampleLaw rate) ρ
    (fun pair => f (LCFSCycleFuture.observedFuture pair))
    (hf.comp LCFSCycleFuture.measurable_observedFuture) (fun _ _ => hBound _)
    (∫ path, f path ∂cycleFutureLaw rate)
    (fun t => LCFSBusyMean.integral_of_preserving (cycle_observedFuture_preserving hr t) hf)
    LCFSCycleFuture.rootTime LCFSCycleFuture.measurable_rootTime
    (fun pair => LCFSCycleRootSampling.futureBlocks pair.1)
    (LCFSCycleRootSampling.stationary_futureBlocks_preserving hr hRate)
    (fun pair => f (view pair)) (hf.comp measurable_view) (by
      filter_upwards [LCFSCycleFuture.ae_root_future_match hr hRate] with pair hp
      intro t ht
      exact congrArg f (hp t ht))
  exact tendsto_nhds_unique hSource hCycle

/-- Equality of the actual stationary source and reversible cycle future
packet-path laws, proved without assuming their stationary identification. -/
theorem future_law_eq {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    sourceFutureLaw rate = cycleFutureLaw rate := by
  classical
  have := LCFSSourcePaths.law_probability hr
  have := LCFSConcreteCycles.pathLaw_probability hr hRate
  have : IsProbabilityMeasure (sourceFutureLaw rate) := by unfold sourceFutureLaw; infer_instance
  have : IsProbabilityMeasure (cycleFutureLaw rate) := by unfold cycleFutureLaw; infer_instance
  ext events hEvents
  have h := bounded_future_integral_eq hr hRate (events.indicator (fun _ : Paths => (1 : ℝ)))
    (measurable_const.indicator hEvents) (fun path => by
      by_cases hp : path ∈ events <;> simp [hp])
  simp only [integral_indicator_const _ hEvents, smul_eq_mul, mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

def halfLine (n : ℕ) : Set (ℝ × ℝ) := {point | -(n : ℝ) ≤ point.1}

theorem measurableSet_halfLine (n : ℕ) : MeasurableSet (halfLine n) :=
  measurableSet_le measurable_const measurable_fst

theorem halfLine_monotone : Monotone halfLine := by
  intro m n h point hp
  change -(m : ℝ) ≤ point.1 at hp
  change -(n : ℝ) ≤ point.1
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem halfLine_cover : (⋃ n, halfLine n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro point
  obtain ⟨n, hn⟩ := exists_nat_ge (-point.1)
  apply Set.mem_iUnion.mpr
  exact ⟨n, by change -(n : ℝ) ≤ point.1; linarith⟩

theorem restriction_eq_translate_cut (n : ℕ) (μ : Paths) :
    MeasureExhaustionLaw.restriction halfLine n μ =
      LCFSCycles.moveOrigin (n : ℝ) (cut (LCFSCycles.moveOrigin (-(n : ℝ)) μ)) := by
  have hPreimage : LCFSCycles.moveEvent (-(n : ℝ)) ⁻¹' futureSet = halfLine n := by
    ext point
    change 0 ≤ point.1 - (-(n : ℝ)) ↔ -(n : ℝ) ≤ point.1
    constructor <;> intro h <;> linarith
  have hId : LCFSCycles.moveEvent (n : ℝ) ∘ LCFSCycles.moveEvent (-(n : ℝ)) = id := by
    funext point
    ext <;> simp only [Function.comp_apply, LCFSCycles.moveEvent, id_eq] <;> ring
  unfold LCFSCycles.moveOrigin cut
  rw [Measure.restrict_map (LCFSCycles.measurable_moveEvent _) measurableSet_futureSet,
    Measure.map_map (LCFSCycles.measurable_moveEvent _) (LCFSCycles.measurable_moveEvent _),
    hId, Measure.map_id, hPreimage]
  rfl

/-- The full two-sided stationary source-driven packet law equals the
stationary reversible cycle law. This is the concrete stationary-law
identification; it is not an assumption supplied to a reversal interface. -/
theorem stationary_law_eq {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    LCFSSourcePaths.law rate = LCFSConcreteCycles.pathLaw rate := by
  have := LCFSSourcePaths.law_probability hr
  have := LCFSConcreteCycles.pathLaw_probability hr hRate
  apply MeasureExhaustionLaw.eq_of_restriction_laws halfLine measurableSet_halfLine
    halfLine_monotone halfLine_cover
  intro n
  have hMap (R : Measure Paths) :
      R.map (MeasureExhaustionLaw.restriction halfLine n) =
      ((R.map (LCFSCycles.moveOrigin (-(n : ℝ)))).map cut).map (LCFSCycles.moveOrigin (n : ℝ)) := by
    rw [Measure.map_map (LCFSCycles.measurable_moveOrigin _) measurable_cut,
      Measure.map_map ((LCFSCycles.measurable_moveOrigin _).comp measurable_cut)
        (LCFSCycles.measurable_moveOrigin _)]
    congr 1
    funext μ
    exact restriction_eq_translate_cut n μ
  rw [hMap, hMap, (LCFSSourcePaths.law_stationary hr (-(n : ℝ))).map_eq,
    (LCFSConcreteCycles.pathLaw_stationary hr (-(n : ℝ))).map_eq]
  exact congrArg (fun law => law.map (LCFSCycles.moveOrigin (n : ℝ))) (future_law_eq hr hRate)

/-- Full stationary marked packet-path reversal of the original queue
constructed causally from its actual external exponential source. -/
theorem source_path_reversal {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving LCFSCycles.reversePath (LCFSSourcePaths.law rate) (LCFSSourcePaths.law rate) := by
  rw [stationary_law_eq hr hRate]
  exact LCFSConcreteCycles.pathLaw_reverse_preserving hr hRate
/-- The original stationary queue's complete departure-process law is the
reflected external-source law, with no input count-law assumption supplied. -/
theorem departure_reflected_source_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSSourcePaths.law rate).map LCFSCycles.departureProcess =
      (EquilibriumExponential.sourceLaw rate).map PoissonDeparture.reflect := by
  have hMap : (LCFSSourcePaths.law rate).map LCFSCycles.departureProcess =
      (((LCFSSourcePaths.law rate).map LCFSCycles.reversePath).map LCFSCycles.arrivalProcess).map
        PoissonDeparture.reflect := by
    rw [Measure.map_map PoissonDeparture.measurable_reflect LCFSCycles.measurable_arrivalProcess,
      Measure.map_map (PoissonDeparture.measurable_reflect.comp LCFSCycles.measurable_arrivalProcess)
        LCFSCycles.measurable_reversePath]
    congr 1
    funext path
    exact LCFSCycles.reverse_swaps path
  rw [hMap, (source_path_reversal hr hRate).map_eq, LCFSSourcePaths.law_arrival_marginal hr]
end ButterflyQueues.LCFSStationaryIdentification
