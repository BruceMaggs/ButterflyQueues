module
public import ButterflyQueues.FiniteArrivalSelection
public import ButterflyQueues.SourceRoutingFactorization
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.RoutedPoissonWindows
open BilateralRenewal
abbrev SplitSample := (Gaps × ℝ) × (ℤ → Bool)

/-- The actual locally routed arrival measure already used by the FIFO
source construction. The duration mark is discarded, not the routing mark. -/
def input (port : Bool) (pair : StationaryFirstLevel.Sample × ℝ) : Measure ℝ :=
  (StationaryFirstLevel.state pair port).map Prod.fst

theorem measurable_input (port : Bool) : Measurable (input port) :=
  (Measure.measurable_map _ measurable_fst).comp
    ((measurable_pi_apply port).comp StationaryFirstLevel.measurable_state)

def splitInput (port : Bool) (pair : SplitSample) : Measure ℝ :=
  input port (SourceRoutingFactorization.packPhase pair)

theorem splitInput_eq (port : Bool) (pair : SplitSample) :
    splitInput port pair = Measure.sum (fun i : ℤ =>
      if pair.2 i = port then Measure.dirac (anchor pair.1.1 i - pair.1.2) else 0) := by
  classical
  unfold splitInput input StationaryFirstLevel.state MarkedCampbell.countingMeasure
  rw [Measure.map_sum measurable_fst.aemeasurable]
  apply congrArg Measure.sum
  funext i
  simp only [StationaryFirstLevel.packets, SourceRoutingFactorization.packPhase,
    SourceRoutingFactorization.pack, StationaryFirstLevel.gaps]
  split_ifs <;> simp [MarkedCampbell.eventMeasure, Measure.map_dirac' measurable_fst]
  rfl

theorem split_count (port : Bool) (pair : SplitSample) (region : Set ℝ)
    (hRegion : MeasurableSet region)
    (hFinite : Set.Finite {i | anchor pair.1.1 i - pair.1.2 ∈ region}) :
    (splitInput port pair region).toReal =
      RandomMarkedCount.counts (FiniteArrivalSelection.window region pair.1, pair.2) port := by
  classical
  rw [splitInput_eq, Measure.sum_apply _ hRegion]
  have hSupport : ∀ i, i ∉ FiniteArrivalSelection.window region pair.1 →
      ((if pair.2 i = port then Measure.dirac (anchor pair.1.1 i - pair.1.2) else 0) : Measure ℝ) region = 0 := by
    intro i hi
    have hm : anchor pair.1.1 i - pair.1.2 ∉ region := by
      intro hm
      exact hi ((FiniteArrivalSelection.mem_select_iff _ pair.1 i).mpr ⟨hFinite, hm⟩)
    split_ifs <;> simp [Measure.dirac_apply', hRegion, hm]
  rw [tsum_eq_sum hSupport]
  have hTerm (i : ℤ) (hi : i ∈ FiniteArrivalSelection.window region pair.1) :
      ((if pair.2 i = port then Measure.dirac (anchor pair.1.1 i - pair.1.2) else 0) : Measure ℝ) region =
        if pair.2 i = port then (1 : ℝ≥0∞) else 0 := by
    have hm := ((FiniteArrivalSelection.mem_select_iff _ pair.1 i).mp hi).2
    split_ifs <;> simp [Measure.dirac_apply', hRegion, hm]
  rw [Finset.sum_congr rfl hTerm]
  rw [ENNReal.toReal_sum (fun i hi => by split_ifs <;> simp)]
  unfold RandomMarkedCount.counts
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

def realCounts (a : ℝ) (T : ℝ≥0) (pair : StationaryFirstLevel.Sample × ℝ) (port : Bool) : ℝ :=
  (input port pair (Set.Ioc a (a + T))).toReal

theorem measurable_realCounts (a : ℝ) (T : ℝ≥0) : Measurable (realCounts a T) :=
  measurable_pi_iff.mpr (fun port =>
    ((Measure.measurable_coe measurableSet_Ioc).comp (measurable_input port)).ennreal_toReal)

/-- Exact two-port count law in one real time window, on the original
marked Poisson source sample with its original local-arrival routing. -/
theorem joint_window_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (a : ℝ) (T : ℝ≥0) :
    (FirstLevelDepartureStreams.samplingLaw rate p).map (realCounts a T) =
      Measure.pi (fun port => (poissonMeasure
        (PoissonColourCounts.colourRate (rate * T) (bernoulliMeasure true false p) port)).map
          (fun n : ℕ => (n : ℝ))) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hLaw := RandomMarkedCount.counts_joint_law (bernoulliMeasure true false p)
    (FiniteArrivalSelection.window (Set.Ioc a (a + T)))
    (FiniteArrivalSelection.measurable_window _ measurableSet_Ioc) (rate * T)
    (FiniteArrivalSelection.window_count_law hr a T)
  rw [← (SourceRoutingFactorization.packPhase_preserving hr p).map_eq,
    Measure.map_map (measurable_realCounts a T)
      (show Measurable SourceRoutingFactorization.packPhase from
        SourceRoutingFactorization.packPhaseEquiv.measurable)]
  calc
    _ = _ := ?_
    _ = _ := hLaw
  apply Measure.map_congr
  have hFinite := (Measure.quasiMeasurePreserving_fst
    (μ := PoissonOriginCalibration.samplingLaw rate)
    (ν := QueueInput.inputLaw (bernoulliMeasure true false p))).ae
      (FiniteArrivalSelection.ae_window_finite hr a (a + T))
  filter_upwards [hFinite] with pair hp
  funext port
  exact split_count port pair _ measurableSet_Ioc hp
end ButterflyQueues.RoutedPoissonWindows
