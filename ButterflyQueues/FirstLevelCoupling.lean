module
public import ButterflyQueues.FiniteStationaryCouplingProperties
public import ButterflyQueues.FirstLevelSourceRegularity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.FiniteStationaryCoupling
open Butterfly TailCoupling RoutedQueueRestriction

theorem alignment_self (a : ℕ → ℝ) : alignment a a = (0, 0) := by
  classical
  unfold alignment
  rw [Nat.nth_zero_of_zero (by rfl)]
  rfl

theorem positive_of_shift (a b : TwoSidedMerge.Stream) (k : ℤ)
    (h : ∀ i, b.time i = a.time (i + k)) : positive b = positive a := by
  let ca := timeCut a.time 0
  let cb := timeCut b.time 0
  have hFirst := (timeCut_spec b 0 cb).mpr le_rfl
  rw [h cb] at hFirst
  have hLower := (timeCut_spec a 0 (cb + k)).mp hFirst
  have hPrevious : b.time (cb - 1) ≤ 0 := by
    apply le_of_not_gt
    intro hp
    have hIndex := (timeCut_spec b 0 (cb - 1)).mp hp
    dsimp [cb] at hIndex
    omega
  have hUpper : ¬ca ≤ cb - 1 + k := by
    intro hi
    have hp := (timeCut_spec a 0 (cb - 1 + k)).mpr hi
    rw [← h] at hp
    linarith
  have hCut : cb + k = ca := by dsimp [ca] at *; omega
  funext n
  change b.time (cb + (n : ℤ)) = a.time (ca + (n : ℤ))
  rw [h]
  congr 1
  omega

variable {d : ℕ} {rate : ℝ≥0} {p : unitInterval}

theorem first_port_compare (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : InitialLayer d) (sample : StationaryCouplingBase.Sample d) (v : Address d) (port : Bool)
    (hRegular : FirstLevelSourceRegularity.Regular rate (StationaryCouplingBase.sources sample.val v))
    (hDensity : Tendsto (fun n => (Nat.count (fun k : ℕ =>
      (StationaryCouplingBase.history sample).2 v (k : ℤ) = port) n : ℝ) / (n : ℝ)) atTop
      (𝓝 (QueueInput.portProbability p port))) :
    Equivalent ((first hr hp hp' hLoad initial).output (StationaryCouplingBase.history sample) v port)
      (positive ((first hr hp hp' hLoad initial).reference.base.input.output
        (StationaryCouplingBase.projection sample) v port)) ∧
    Tendsto (fun n => (first hr hp hp' hLoad initial).output (StationaryCouplingBase.history sample)
      v port n / (n : ℝ)) atTop (𝓝 ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)) ∧
    (∀ᶠ t : ℝ in atTop,
      queueWorkload (firstArrival (StationaryCouplingBase.history sample) v port) (initial v port).clearance t =
        MarkedWorkload.workload
          (StationaryFirstLevel.state (StationaryCouplingBase.sources sample.val v) port) t) := by
  let pair := StationaryCouplingBase.sources sample.val v
  let a := FirstLevelSourceRegularity.stream hr pair hRegular
  let routing := FirstLevelDepartureStreams.marks pair.1
  have hRec : BilateralSelection.Recurs routing port := (hRegular.2.2.2 port).2
  have hOriginalStable := (hRegular.2.2.2 port).1
  have hStable : RoutedFifo.Stable a.time routing port := by
    intro i
    change Tendsto (Loynes.pastSum
      (RoutedFifo.increment (FirstLevelDepartureStreams.arrival pair.1 pair.2) routing port) i) atTop atBot
    rw [FirstLevelDepartureStreams.increment_eq]
    exact hOriginalStable i
  have hMean : Tendsto (fun n => positive a n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) :=
    forward_average_int_shift a.time (rate : ℝ)⁻¹ hRegular.1 (timeCut a.time 0)
  have hMarks : QueueCouplingStep.marks a (positive a) routing =
      fun k : ℕ => (StationaryCouplingBase.history sample).2 v (k : ℤ) := by
    funext k
    dsimp only [QueueCouplingStep.marks, QueueCouplingStep.offset]
    rw [alignment_self]
    simp only [Nat.cast_zero, add_zero, sub_zero]
    rfl
  have hFiniteA : QueueCouplingStep.selectedArrival a (positive a) routing port =
      firstArrival (StationaryCouplingBase.history sample) v port := by
    funext n
    dsimp only [QueueCouplingStep.selectedArrival]
    rw [hMarks]
    rfl
  have hD : Tendsto (fun n => (Nat.count
      (fun k => QueueCouplingStep.marks a (positive a) routing k = port) n : ℝ) / (n : ℝ)) atTop
      (𝓝 (QueueInput.portProbability p port)) := by rw [hMarks]; exact hDensity
  have hCmp := QueueCouplingStep.compare a (positive a) routing port (initial v port) hStable hRec
    (rate : ℝ)⁻¹ (QueueInput.portProbability p port) (FirstLevelDepartureStreams.port_positive p hp hp' port)
    (FirstLevelDepartureStreams.port_load hr p hLoad port) (equivalent_refl _) hMean hD
  let dep := departureStream a routing port hStable hRec
  let canonical := (first hr hp hp' hLoad initial).reference.base.input.output
    (StationaryCouplingBase.projection sample) v port
  have hSep : TwoSidedMerge.Separated dep.time :=
    RoutedFifo.separated_selectedDeparture a.time routing port
      (fun i => Loynes.pastSum_bounded _ i (hStable i)) hRec
  have hCount : TwoSidedMerge.countingMeasure dep =
      (StationaryFirstLevel.state pair port).map MarkedCampbell.departureEpoch :=
    FirstLevelDepartureStreams.countingMeasure_eq_output pair.1 pair.2 port hRec hOriginalStable
  have hCanonical (i : ℤ) : canonical.time i = dep.time (i + CanonicalDeparture.normalizationOffset dep.time) := by
    change CanonicalDeparture.enumerate ((StationaryFirstLevel.state pair port).map MarkedCampbell.departureEpoch) i = _
    rw [← hCount]
    exact CanonicalDeparture.enumerate_count dep hSep i
  have hPositive : positive canonical = positive dep :=
    positive_of_shift dep canonical (CanonicalDeparture.normalizationOffset dep.time) hCanonical
  constructor
  · rw [hFiniteA] at hCmp
    rw [hPositive]
    exact hCmp.1
  · constructor
    · exact switch_output_average (positive a)
        (fun k : ℕ => (StationaryCouplingBase.history sample).2 v (k : ℤ)) port (initial v port)
        (rate : ℝ)⁻¹ (QueueInput.portProbability p port) (FirstLevelDepartureStreams.port_positive p hp hp' port)
        (FirstLevelDepartureStreams.port_load hr p hLoad port) hMean hDensity
    · rw [hFiniteA] at hCmp
      filter_upwards [hCmp.2] with t ht
      exact ht.trans (MarkedWorkload.firstLevel_workload_eq pair.1 pair.2 port hRec hOriginalStable t).symm

theorem first_matches (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : InitialLayer d) : Matches (first hr hp hp' hLoad initial) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hInclude := FullMeasureSubtype.inclusion_preserving (StationaryCouplingBase.measurableSet_good d hr p)
    (StationaryCouplingBase.ae_good d hr p hp hp' hLoad)
  have hSources := (StationaryCouplingBase.sources_preserving d hr p).comp hInclude
  have hFamily : ∀ᵐ sources ∂BilateralButterflyConstruction.sourceLaw d rate p,
      ∀ v, FirstLevelSourceRegularity.Regular rate (sources v) := by
    rw [ae_all_iff]
    intro v
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address d => FirstLevelDepartureStreams.samplingLaw rate p) v).quasiMeasurePreserving.ae
      (FirstLevelSourceRegularity.ae_regular hr p hp hp' hLoad)
  have hRegular := hSources.quasiMeasurePreserving.ae hFamily
  have hMarkMap := (measurePreserving_snd
    (μ := Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate))
    (ν := QueueInput.routingInputLaw (Address d) p)).comp
      (StationaryCouplingBase.history_preserving d hr p hp hp' hLoad)
  have hMarks := hMarkMap.quasiMeasurePreserving.ae (RatedButterfly.ae_goodMarks_family (Address d) p)
  unfold Matches
  filter_upwards [hRegular, hMarks] with sample hSample hRouting
  have hCompare (v : Address d) (port : Bool) := first_port_compare hr hp hp' hLoad initial sample v port
    (hSample v) ((hRouting v).2.1 port)
  refine ⟨fun v port => (hCompare v port).1, fun v port => (hCompare v port).2.1, ?_⟩
  have hCurrent : ∀ᶠ t : ℝ in atTop, ∀ q : Address d × Bool,
      queueWorkload (firstArrival (StationaryCouplingBase.history sample) q.1 q.2)
        (initial q.1 q.2).clearance t =
      MarkedWorkload.workload (StationaryFirstLevel.state
        (StationaryCouplingBase.sources sample.val q.1) q.2) t :=
    Filter.eventually_all.mpr (fun q => (hCompare q.1 q.2).2.2)
  filter_upwards [hCurrent] with t ht
  funext level q
  change (if level = 0 then
      queueWorkload (firstArrival (StationaryCouplingBase.history sample) q.1 q.2)
        (initial q.1 q.2).clearance t else 0) =
    (if level = 0 then MarkedWorkload.workload (StationaryFirstLevel.state
      (StationaryCouplingBase.sources sample.val q.1) q.2) t else 0)
  split_ifs
  · exact ht q
  · rfl

/-- All finite-start service levels synchronize with the assembled stationary
reference, under the routing-law-preserving construction. -/
theorem network_matches (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → InitialLayer d) : Matches (network d hd hr hp hp' hLoad initial) :=
  iterate_matches hr hp hp' hLoad (steps d initial) (first hr hp hp' hLoad (initial ⟨0, hd⟩))
    (first_matches hr hp hp' hLoad (initial ⟨0, hd⟩))

end ButterflyQueues.FiniteStationaryCoupling
