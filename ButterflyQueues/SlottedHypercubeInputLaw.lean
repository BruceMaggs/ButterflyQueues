module
public import ButterflyQueues.SlottedHypercubeInterior
public import ButterflyQueues.NestedRoutingCoordinates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedHypercubeInputLaw
open Butterfly SlottedTime SlottedBypassLayer SlottedBypassPacketHistory
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)

def rawHistory : (n : ℕ) → (hn : n < d) →
    (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.Sample →
      NestedRoutingLaw.History (BypassPoissonBoundary.Sample d) (Address d) (n + 1)
  | 0, _, sample => sample.val
  | n + 1, _, sample => (rawHistory n (by omega) sample.val.1, sample.val.2)

theorem rawHistory_preserving (n : ℕ) (hn : n < d) :
    MeasurePreserving (rawHistory hr hp hp' hLoad n hn)
      (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.measure
      (NestedRoutingLaw.law (BypassPoissonBoundary.law d rate p) p (n + 1)) := by
  induction n with
  | zero =>
    let old := BypassPoissonBoundary.layer d hr hp hp'
    let stage : Fin d := BypassPoissonBoundary.incomingStage ⟨0, by omega⟩
    exact FullMeasureSubtype.inclusion_preserving
      (BypassStationaryLayer.measurableSet_good old.input stage)
      (BypassStationaryLayer.ae_good old.input stage hr p hp hp' hLoad old.rates)
  | succ n ih =>
    let old := (BypassNativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference.base
    let stage : Fin d := ⟨n, by omega⟩
    exact ((ih (by omega)).prod (MeasurePreserving.id (QueueInput.routingInputLaw (Address d) p))).comp
      (FullMeasureSubtype.inclusion_preserving (BypassStationaryLayer.measurableSet_good old.input stage)
        (BypassStationaryLayer.ae_good old.input stage hr p hp hp' hLoad old.rates))

theorem root_births (c : Clock) (n : ℕ) (hn : n < d)
    (sample : (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference.base.Sample) (v : Address d) :
    (((native c hr hp hp' hLoad n hn).records sample 0 (v, false)).map Prod.fst +
      ((native c hr hp hp' hLoad n hn).records sample 0 (v, true)).map Prod.fst) =
      ButterflyPoissonMerges.merge (BypassPoissonBoundary.incomingStage (⟨0, by omega⟩ : Fin d))
        (BypassPoissonBoundary.ports (NestedRoutingLaw.source (n + 1) (rawHistory hr hp hp' hLoad n hn sample))) v := by
  induction n with
  | zero =>
    let old := BypassPoissonBoundary.layer d hr hp hp'
    let C := boundary c old
    let stage : Fin d := BypassPoissonBoundary.incomingStage ⟨0, by omega⟩
    change (events C stage sample.val v false).map Prod.fst +
      (events C stage sample.val v true).map Prod.fst = _
    rw [routing_partition, arrivals_points]
    exact (StationaryButterflyStep.merged_countingMeasure old.input stage sample.val.1 v).symm.trans
      (BypassPoissonBoundary.external_eq d hr hp hp' stage sample.val.1 v)
  | succ n ih =>
    let old := (BypassNativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
    have hl : old.length = n + 1 := BypassNativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)
    change ((if 0 = old.length then _ else (native c hr hp hp' hLoad n (by omega)).records sample.val.1 0 (v, false)).map Prod.fst +
      (if 0 = old.length then _ else (native c hr hp hp' hLoad n (by omega)).records sample.val.1 0 (v, true)).map Prod.fst) = _
    rw [ite_eq_right (by omega : 0 ≠ old.length), ite_eq_right (by omega : 0 ≠ old.length)]
    exact ih (by omega) sample.val.1

theorem flatten_source {Ω I : Type} [MeasurableSpace Ω] (n : ℕ) (history : NestedRoutingLaw.History Ω I n) :
    (NestedRoutingCoordinates.flatten Ω I n history).1 = NestedRoutingLaw.source n history := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih history.1

def driving (k : ℕ) (c : Clock) (sample : (SlottedHypercubeInterior.Model k hr hp hp' hLoad).base.Sample) :
    (Address (k + 1) → Measure ℝ) × (Fin (k + 1) → TailCoupling.Marks (k + 1)) :=
  ((fun v => ((native c hr hp hp' hLoad k (by omega)).records sample 0 (v, false)).map Prod.fst +
      ((native c hr hp hp' hLoad k (by omega)).records sample 0 (v, true)).map Prod.fst),
    (NestedRoutingCoordinates.flatten (BypassPoissonBoundary.Sample (k + 1)) (Address (k + 1)) (k + 1)
      (rawHistory hr hp hp' hLoad k (by omega) sample)).2)

/-- Actual first-level births and the retained choices used at every queue
jointly have the prescribed independent external-Poisson/iid-routing law. -/
theorem input_and_routing_law (k : ℕ) (c : Clock) :
    MeasurePreserving (driving hr hp hp' hLoad k c) (SlottedHypercubeInterior.Model k hr hp hp' hLoad).base.measure
      ((Measure.infinitePi (fun _ : Address (k + 1) => EquilibriumExponential.sourceLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) := by
  have := BypassPoissonBoundary.law_probability (k + 1) hr hp hp'
  let μ := BypassPoissonBoundary.law (k + 1) rate p
  let stage : Fin (k + 1) := BypassPoissonBoundary.incomingStage ⟨0, by omega⟩
  let observe := fun sample : BypassPoissonBoundary.Sample (k + 1) =>
    ButterflyPoissonMerges.merge stage (BypassPoissonBoundary.ports sample)
  have hObserve : MeasurePreserving observe μ
      (Measure.infinitePi (fun _ : Address (k + 1) => EquilibriumExponential.sourceLaw rate)) :=
    ⟨(ButterflyPoissonMerges.measurable_merge stage).comp BypassPoissonBoundary.measurable_ports,
      BypassPoissonBoundary.external_joint_law (k + 1) hr hp hp' stage⟩
  let flat := NestedRoutingCoordinates.flatten (BypassPoissonBoundary.Sample (k + 1)) (Address (k + 1)) (k + 1)
  have hFlat := (NestedRoutingCoordinates.flatten_preserving (ι := Address (k + 1)) μ p (k + 1)).comp
    (rawHistory_preserving hr hp hp' hLoad k (by omega))
  have hAll := (hObserve.prod (MeasurePreserving.id (RatedButterfly.routingLaw (k + 1) p))).comp hFlat
  have he : Prod.map observe id ∘ flat ∘ rawHistory hr hp hp' hLoad k (by omega) = driving hr hp hp' hLoad k c := by
    funext sample
    apply Prod.ext
    · funext v
      change observe (flat (rawHistory hr hp hp' hLoad k (by omega) sample)).1 v =
        ((native c hr hp hp' hLoad k (by omega)).records sample 0 (v, false)).map Prod.fst +
          ((native c hr hp hp' hLoad k (by omega)).records sample 0 (v, true)).map Prod.fst
      rw [root_births]
      exact congrArg (fun s => observe s v) (flatten_source (k + 1) (rawHistory hr hp hp' hLoad k (by omega) sample))
    · rfl
  exact he ▸ hAll

end ButterflyQueues.SlottedHypercubeInputLaw
