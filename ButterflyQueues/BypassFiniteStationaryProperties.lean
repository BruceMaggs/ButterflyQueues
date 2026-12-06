module
public import ButterflyQueues.BypassFiniteStationaryCoupling
public import ButterflyQueues.QueueCouplingStep

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.BypassFiniteStationaryCoupling
open Butterfly TailCoupling RoutedQueueRestriction

variable {d : ℕ} {rate : ℝ≥0} {p : unitInterval}

def Matches (model : Construction d rate p) : Prop :=
  ∀ᵐ sample ∂model.measure,
    (∀ v port, Equivalent (model.output (model.noise sample) v port)
      (positive (model.reference.base.input.output (model.projection sample) v port))) ∧
    (∀ v port, Tendsto (fun n => model.output (model.noise sample) v port n / (n : ℝ)) atTop
      (𝓝 ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) ∧
    (∀ᶠ t : ℝ in atTop, model.state t (model.noise sample) = model.reference.state t (model.projection sample))

theorem positive_monotone (stream : TwoSidedMerge.Stream) : Monotone (positive stream) := by
  intro i j hij
  apply stream.ordered
  have hCast : (i : ℤ) ≤ (j : ℤ) := Int.ofNat_le.mpr hij
  change timeCut stream.time 0 + (i : ℤ) ≤ timeCut stream.time 0 + (j : ℤ)
  omega

theorem input_mean (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (old : Construction d rate p) (stage : Fin d) (sample : old.Sample)
    (hMono : ∀ v port, Monotone (old.output (old.noise sample) v port))
    (hRate : ∀ v port, Tendsto (fun n => old.output (old.noise sample) v port n / (n : ℝ)) atTop
      (𝓝 ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) (v : Address d) :
    Tendsto (fun n => nextInput old stage (old.noise sample) v n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) := by
  have hMean : 0 < (rate : ℝ)⁻¹ := inv_pos.mpr hr
  have hF := FirstLevelDepartureStreams.port_positive p hp hp' false
  have hT := FirstLevelDepartureStreams.port_positive p hp hp' true
  have h := mergeArrivals_average
    (old.output (old.noise sample) v false) (old.output (old.noise sample) (flipBit stage v) true)
    ((rate : ℝ)⁻¹ * (QueueInput.portProbability p false)⁻¹)
    ((rate : ℝ)⁻¹ * (QueueInput.portProbability p true)⁻¹)
    (hMono _ _) (hMono _ _)
    (mul_pos hMean (inv_pos.mpr hF)) (mul_pos hMean (inv_pos.mpr hT))
    (hRate v false) (hRate (flipBit stage v) true)
  rw [StationaryButterflyStep.harmonic_port_mean hr p hp hp'] at h
  exact h

theorem input_equivalent (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (old : Construction d rate p) (stage : Fin d) (sample : old.Sample)
    (hMono : ∀ v port, Monotone (old.output (old.noise sample) v port))
    (hTail : ∀ v port, Equivalent (old.output (old.noise sample) v port)
      (positive (old.reference.base.input.output (old.projection sample) v port)))
    (hRate : ∀ v port, Tendsto (fun n => old.output (old.noise sample) v port n / (n : ℝ)) atTop
      (𝓝 ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹))) (v : Address d) :
    Equivalent (nextInput old stage (old.noise sample) v) (referencePositive old stage sample v) := by
  let left := old.reference.base.input.output (old.projection sample) v false
  let right := old.reference.base.input.output (old.projection sample) (flipBit stage v) true
  have hMerged : mergeArrivals (positive left) (positive right) = referencePositive old stage sample v := by
    funext n
    exact Bilateral.merge_restriction left right 0 n
  rw [← hMerged]
  apply merge_equivalent _ _ _ _ (hMono _ _) (hMono _ _)
    (positive_monotone left) (positive_monotone right) (hTail v false) (hTail _ true)
  · exact unbounded_of_average _ _
      (mul_pos (inv_pos.mpr hr) (inv_pos.mpr (FirstLevelDepartureStreams.port_positive p hp hp' false)))
      (hRate v false)
  · exact unbounded_of_average _ _
      (mul_pos (inv_pos.mpr hr) (inv_pos.mpr (FirstLevelDepartureStreams.port_positive p hp hp' true)))
      (hRate (flipBit stage v) true)


theorem next_compare (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : Construction d rate p) (stage : Fin d) (initial : InitialLayer d)
    (sample : NextSample old stage)
    (hMono : ∀ v port, Monotone (old.output (old.noise sample.val.1) v port))
    (hTail : ∀ v port, Equivalent (old.output (old.noise sample.val.1) v port)
      (positive (old.reference.base.input.output (old.projection sample.val.1) v port)))
    (hRate : ∀ v port, Tendsto (fun n => old.output (old.noise sample.val.1) v port n / (n : ℝ)) atTop
      (𝓝 ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)))
    (hStable : ∀ v, RoutedFifo.Stable (referenceInput old stage sample.val.1 v).time (sample.val.2 v) true)
    (hDensity : ∀ v port, Tendsto
      (fun n => (Nat.count (fun k : ℕ => (nextNoise old stage sample).2 v (k : ℤ) = port) n : ℝ) /
        (n : ℝ)) atTop (𝓝 (QueueInput.portProbability p port))) (v : Address d) (port : Bool) :
    Equivalent ((next hr hp hp' hLoad old stage initial).output (nextNoise old stage sample) v port)
      (positive ((next hr hp hp' hLoad old stage initial).reference.base.input.output
        (nextProjection old stage sample) v port)) ∧
    Tendsto (fun n => (next hr hp hp' hLoad old stage initial).output
      (nextNoise old stage sample) v port n / (n : ℝ)) atTop
      (𝓝 ((rate : ℝ)⁻¹ * (QueueInput.portProbability p port)⁻¹)) ∧
    (∀ᶠ t : ℝ in atTop,
      (if port then queueWorkload (nextArrival old stage (nextNoise old stage sample) v true)
        (initial v true).clearance t else 0) =
      BypassStationaryLayer.queueWorkload old.reference.base.input stage
        (nextProjection old stage sample) t (v, port)) := by
  let a := referenceInput old stage sample.val.1 v
  let b := nextInput old stage (old.noise sample.val.1) v
  let routing := sample.val.2 v
  have hEq : Equivalent b (positive a) := input_equivalent hr hp hp' old stage sample.val.1 hMono hTail hRate v
  have hMean : Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) :=
    input_mean hr hp hp' old stage sample.val.1 hMono hRate v
  have hRec (port : Bool) : BilateralSelection.Recurs routing port := sample.property.1 v port
  have hMarks : (fun k : ℕ => (nextNoise old stage sample).2 v (k : ℤ)) =
      QueueCouplingStep.marks a b routing := by funext k; rfl
  have hD (port : Bool) : Tendsto
      (fun n => (Nat.count (fun k => QueueCouplingStep.marks a b routing k = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 (QueueInput.portProbability p port)) := by
    rw [← hMarks]
    exact hDensity v port
  have hFiniteA (port : Bool) : QueueCouplingStep.selectedArrival a b routing port =
      nextArrival old stage (nextNoise old stage sample) v port := by funext n; rfl
  cases port
  · have hSelected := QueueCouplingStep.selected_equivalent a b routing false _
      (FirstLevelDepartureStreams.port_positive p hp hp' false) hEq (hD false)
    have hReferenceOut : (fun n => positive a
        (Nat.nth (fun k => positiveMarks a routing k = false) n)) =
        positive ((next hr hp hp' hLoad old stage initial).reference.base.input.output
          (nextProjection old stage sample) v false) := by
      funext n
      exact RoutedQueueRestriction.selected_positive a routing false (hRec false) n
    rw [hFiniteA false, hReferenceOut] at hSelected
    refine ⟨hSelected, ?_, ?_⟩
    · exact selectedArrival_average b _ _ _ (FirstLevelDepartureStreams.port_positive p hp hp' false)
        hMean (hDensity v false)
    · exact Eventually.of_forall (fun t => (BypassStationaryLayer.straight_workload_zero
        old.reference.base.input stage (nextProjection old stage sample) t v).symm)
  · have hCmp := QueueCouplingStep.compare a b routing true (initial v true) (hStable v) (hRec true)
      (rate : ℝ)⁻¹ (QueueInput.portProbability p true) (FirstLevelDepartureStreams.port_positive p hp hp' true)
      (BypassRatedButterfly.diagonal_load hr hLoad) hEq hMean (hD true)
    have hReferenceOut : positive (RoutedQueueRestriction.departureStream a routing true (hStable v) (hRec true)) =
        positive ((next hr hp hp' hLoad old stage initial).reference.base.input.output
          (nextProjection old stage sample) v true) := by funext n; rfl
    rw [hFiniteA true, hReferenceOut] at hCmp
    refine ⟨hCmp.1, ?_, hCmp.2⟩
    exact switch_output_average b (fun k : ℕ => (nextNoise old stage sample).2 v (k : ℤ)) true
      (initial v true) (rate : ℝ)⁻¹ _ (FirstLevelDepartureStreams.port_positive p hp hp' true)
      (BypassRatedButterfly.diagonal_load hr hLoad) hMean (hDensity v true)

theorem ae_diagonal_stable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (hRates : ∀ᵐ ω ∂μ, StationaryButterflyStep.OutputRates input rate p ω) :
    ∀ᵐ pair ∂StationaryButterflyStep.sampleLaw p μ, ∀ v,
      RoutedFifo.Stable (StationaryButterflyStep.merged input stage pair.1 v).time (pair.2 v) true := by
  have hu := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := QueueInput.routingInputLaw (Address d) p)).ae hRates
  have hm := (measurePreserving_snd (μ := μ)
    (ν := QueueInput.routingInputLaw (Address d) p)).quasiMeasurePreserving.ae
      (RatedButterfly.ae_goodMarks_family (Address d) p)
  filter_upwards [hu, hm] with pair hp0 hm0
  intro v
  exact RoutedFifo.stable_of_average _ _ _ _ _ (BypassRatedButterfly.diagonal_load hr hLoad)
    (StationaryButterflyStep.merged_average input stage hr p hp hp' pair.1 hp0 v) ((hm0 v).1 true)

theorem next_matches (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (old : Construction d rate p) (stage : Fin d) (initial : InitialLayer d)
    (hMatches : Matches old) : Matches (next hr hp hp' hLoad old stage initial) := by
  have hFull := BypassStationaryLayer.ae_good old.reference.base.input stage hr p hp hp' hLoad
    old.reference.base.rates
  have hInclude := FullMeasureSubtype.inclusion_preserving
    ((BypassStationaryLayer.measurableSet_good old.reference.base.input stage).preimage
      (nextMap_preserving old).measurable)
    ((nextMap_preserving old).quasiMeasurePreserving.ae hFull)
  have hUpstream : MeasurePreserving (fun sample : NextSample old stage => sample.val.1)
      (nextLaw old stage) old.measure :=
    (measurePreserving_fst (μ := old.measure)
      (ν := QueueInput.routingInputLaw (Address d) p)).comp hInclude
  have hOld := hUpstream.quasiMeasurePreserving.ae hMatches
  have hOrder := hUpstream.quasiMeasurePreserving.ae
    (old.noise_preserving.quasiMeasurePreserving.ae old.ordered_output)
  have hReferenceInclude := FullMeasureSubtype.inclusion_preserving
    (BypassStationaryLayer.measurableSet_good old.reference.base.input stage) hFull
  have hReferenceRaw := hReferenceInclude.comp
    (nextProjection_preserving hr hp hp' hLoad old stage)
  have hStable := hReferenceRaw.quasiMeasurePreserving.ae
    (ae_diagonal_stable old.reference.base.input stage hr hp hp' hLoad old.reference.base.rates)
  have hMarksMap := (measurePreserving_snd (μ := old.noiseLaw)
    (ν := QueueInput.routingInputLaw (Address d) p)).comp
      (nextNoise_preserving hr hp hp' hLoad old stage)
  have hMarks := hMarksMap.quasiMeasurePreserving.ae
    (RatedButterfly.ae_goodMarks_family (Address d) p)
  unfold Matches
  filter_upwards [hOld, hOrder, hStable, hMarks] with sample hSample hMono hReferenceStable hRouting
  obtain ⟨hTail, hRate, hState⟩ := hSample
  have hCompare (v : Address d) (port : Bool) := next_compare hr hp hp' hLoad old stage initial sample
    hMono hTail hRate hReferenceStable
    (fun v port => (hRouting v).2.1 port) v port
  refine ⟨fun v port => (hCompare v port).1, fun v port => (hCompare v port).2.1, ?_⟩
  have hCurrent : ∀ᶠ t : ℝ in atTop, ∀ q : Address d × Bool,
      (if q.2 then queueWorkload (nextArrival old stage (nextNoise old stage sample) q.1 true)
        (initial q.1 true).clearance t else 0) =
      BypassStationaryLayer.queueWorkload old.reference.base.input stage
        (nextProjection old stage sample) t q :=
    Filter.eventually_all.mpr (fun q => (hCompare q.1 q.2).2.2)
  filter_upwards [hState, hCurrent] with t hEarlier hNow
  funext level q
  change (if level = old.reference.length then
      (if q.2 then queueWorkload (nextArrival old stage (nextNoise old stage sample) q.1 true)
        (initial q.1 true).clearance t else 0)
      else old.state t (old.noise sample.val.1) level q) =
    (if level = old.reference.length then
      BypassStationaryLayer.queueWorkload old.reference.base.input stage
        (nextProjection old stage sample) t q
      else old.reference.state t (old.projection sample.val.1) level q)
  by_cases hLevel : level = old.reference.length
  · simp only [ite_eq_left hLevel]
    exact hNow q
  · simp only [ite_eq_right hLevel]
    exact congrFun (congrFun hEarlier level) q

theorem iterate_matches (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1)
    (steps : List (Fin d × InitialLayer d)) (old : Construction d rate p)
    (hMatches : Matches old) : Matches (iterate hr hp hp' hLoad steps old) := by
  induction steps generalizing old with
  | nil => exact hMatches
  | cons step steps ih =>
      obtain ⟨stage, initial⟩ := step
      exact ih (next hr hp hp' hLoad old stage initial)
        (next_matches hr hp hp' hLoad old stage initial hMatches)


end ButterflyQueues.BypassFiniteStationaryCoupling
