module
public import ButterflyQueues.RoutedPoissonFamilies
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.RoutedPoissonMeasureCounts
open BilateralRenewal RoutedPoissonWindows

/-- Routing discards arrivals from one port; it never creates new input
events. This is an inequality of actual point measures on every sample. -/
theorem splitInput_le_source (port : Bool) (pair : SplitSample) :
    splitInput port pair ≤ state pair.1 := by
  classical
  apply Measure.le_iff.mpr
  intro region hRegion
  rw [splitInput_eq, state, Measure.sum_apply _ hRegion, Measure.sum_apply _ hRegion]
  apply tsum_le_tsum
  intro i
  dsimp only
  split_ifs <;> simp

variable {k : ℕ}

def counts (a : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (pair : StationaryFirstLevel.Sample × ℝ) (index : Fin k × Bool) : ℝ≥0∞ :=
  input index.2 pair (Set.Ioc (a index.1) (a index.1 + T index.1))

theorem measurable_counts (a : Fin k → ℝ) (T : Fin k → ℝ≥0) : Measurable (counts a T) :=
  measurable_pi_iff.mpr (fun index =>
    (Measure.measurable_coe measurableSet_Ioc).comp (measurable_input index.2))

theorem ae_counts_ne_top {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (a : Fin k → ℝ) (T : Fin k → ℝ≥0) :
    ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate p, ∀ index, counts a T pair index ≠ ⊤ := by
  have hSet : MeasurableSet {pair | ∀ index, counts a T pair index ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun index =>
      ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage
        ((measurable_pi_apply index).comp (measurable_counts a T))).compl)
  have hPres := SourceRoutingFactorization.packPhase_preserving hr p
  rw [← hPres.map_eq]
  apply (ae_map_iff hPres.measurable.aemeasurable hSet).mpr
  have hAll : ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ j : Fin k,
      Set.Finite {i | anchor pair.1 i - pair.2 ∈ Set.Ioc (a j) (a j + T j)} :=
    ae_all_iff.mpr (fun j => FiniteArrivalSelection.ae_window_finite hr (a j) (a j + T j))
  have hf := (Measure.quasiMeasurePreserving_fst
    (μ := PoissonOriginCalibration.samplingLaw rate)
    (ν := QueueInput.inputLaw (bernoulliMeasure true false p))).ae hAll
  filter_upwards [hf] with pair hp
  intro index
  have hBound := Measure.le_iff.mp (splitInput_le_source index.2 pair)
    (Set.Ioc (a index.1) (a index.1 + T index.1)) measurableSet_Ioc
  have hFinite := FiniteArrivalSelection.window_card _ measurableSet_Ioc pair.1 (hp index.1)
  have hSource : state pair.1 (Set.Ioc (a index.1) (a index.1 + T index.1)) ≠ ⊤ := by
    rw [hFinite]
    exact ENNReal.natCast_ne_top _
  exact ne_top_of_le_ne_top hSource hBound

/-- The exact joint routed count law in the extended-nonnegative
point-measure representation, with all finite-count identifications proved. -/
theorem joint_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (a : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (hDisj : Pairwise (fun i j => Disjoint (Set.Ioc (a i) (a i + T i)) (Set.Ioc (a j) (a j + T j)))) :
    (FirstLevelDepartureStreams.samplingLaw rate p).map (counts a T) =
      Measure.pi (fun index : Fin k × Bool => (poissonMeasure
        (PoissonColourCounts.colourRate (rate * T index.1) (bernoulliMeasure true false p) index.2)).map
          (fun n : ℕ => (n : ℝ≥0∞))) := by
  let restore (values : (Fin k × Bool) → ℝ) (index : Fin k × Bool) := ENNReal.ofReal (values index)
  have hRestore : Measurable restore := measurable_pi_iff.mpr
    (fun index => (measurable_pi_apply index).ennreal_ofReal)
  have hEq : counts a T =ᵐ[FirstLevelDepartureStreams.samplingLaw rate p]
      restore ∘ RoutedPoissonFamilies.realCounts a T := by
    filter_upwards [ae_counts_ne_top hr p a T] with pair hp
    funext index
    exact (ENNReal.ofReal_toReal (hp index)).symm
  rw [Measure.map_congr hEq, ← Measure.map_map hRestore (RoutedPoissonFamilies.measurable_realCounts a T),
    RoutedPoissonFamilies.joint_law hr p a T hDisj]
  rw [show restore = (fun values index => ENNReal.ofReal (values index)) from rfl,
    Measure.pi_map_pi (f := fun _ : Fin k × Bool => ENNReal.ofReal)
      (fun _ => (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal).aemeasurable)]
  congr 1
  funext index
  rw [Measure.map_map (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal)
    (measurable_of_countable (fun n : ℕ => (n : ℝ)))]
  congr 1
  funext n
  exact ENNReal.ofReal_natCast n
end ButterflyQueues.RoutedPoissonMeasureCounts
