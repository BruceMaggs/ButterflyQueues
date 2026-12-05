module
public import ButterflyQueues.NativePoissonFuture
public import ButterflyQueues.ButterflyComponentLaws
public import ButterflyQueues.LCFSRoutedLayer
public import ButterflyQueues.RoutedPositivePoints
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.FirstLevelSourceLaw
open Butterfly TailCoupling

def splitFirst (ι : Type) (k : ℕ) :
    (Fin (k + 1) → (ι → ℤ → Bool)) ≃ᵐ (ι → ℤ → Bool) × (Fin k → (ι → ℤ → Bool)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ι → ℤ → Bool) 0

theorem splitFirst_apply (ι : Type) (k : ℕ) (marks : Fin (k + 1) → ι → ℤ → Bool) :
    splitFirst ι k marks = (marks 0, fun s : Fin k => marks s.succ) := by
  change (marks 0, fun s => marks ((0 : Fin (k + 1)).succAbove s)) = _
  rw [Fin.succAbove_zero]

def tailLaw (d k : ℕ) (p : unitInterval) : Measure (Fin k → Marks d) :=
  Measure.infinitePi (fun _ => QueueInput.routingInputLaw (Address d) p)

instance tailLaw_probability (d k : ℕ) (p : unitInterval) : IsProbabilityMeasure (tailLaw d k p) := by
  unfold tailLaw
  infer_instance

theorem splitFirst_preserving (d k : ℕ) (p : unitInterval) :
    MeasurePreserving (splitFirst (Address d) k) (tailLaw d (k + 1) p)
      ((QueueInput.routingInputLaw (Address d) p).prod (tailLaw d k p)) := by
  simpa only [splitFirst, tailLaw, Measure.infinitePi_eq_pi] using
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => QueueInput.routingInputLaw (Address d) p) 0

def sourceTail (k : ℕ) (pair : (Address (k + 1) → BilateralRenewal.Gaps × ℝ) × (Fin (k + 1) → Marks (k + 1))) :
    LCFSRoutedLayer.Sample (Address (k + 1)) × (Fin k → Marks (k + 1)) :=
  (StationaryCouplingBase.sources (pair.1, pair.2 0), fun s => pair.2 s.succ)

/-- The first local routing layer becomes the original marked source;
all remaining local routing choices retain their full independent law. -/
theorem sourceTail_preserving (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (sourceTail k)
      ((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p))
      ((LCFSRoutedLayer.law (Address (k + 1)) rate p).prod (tailLaw (k + 1) k p)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  let μ := Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)
  let ν := QueueInput.routingInputLaw (Address (k + 1)) p
  let η := tailLaw (k + 1) k p
  have hSplit := (MeasurePreserving.id μ).prod (splitFirst_preserving (k + 1) k p)
  have hAssoc := (measurePreserving_prodAssoc μ ν η).symm
    MeasurableEquiv.prodAssoc
  have : IsProbabilityMeasure (StationaryCouplingBase.rawLaw (k + 1) rate p) := by
    unfold StationaryCouplingBase.rawLaw
    infer_instance
  have hSource := (StationaryCouplingBase.sources_preserving (k + 1) hr p).prod (MeasurePreserving.id η)
  convert hSource.comp (hAssoc.comp hSplit) using 1
  · funext pair
    simp only [Function.comp_apply, Prod.map_apply, id_eq, splitFirst_apply]
    rfl
  · rfl
  · rfl

def positiveRouting (d : ℕ) (marks : Fin d → Marks d) : Fin d → Marks d :=
  fun s => StationaryRouting.shiftFamily (marks s) (fun _ => if s.val = 0 then 1 else 0)

theorem positiveRouting_preserving (d : ℕ) (p : unitInterval) :
    MeasurePreserving (positiveRouting d) (RatedButterfly.routingLaw d p) (RatedButterfly.routingLaw d p) := by
  refine ⟨measurable_pi_iff.mpr (fun s =>
    (StationaryRouting.measurable_shiftFamily _).comp (measurable_pi_apply s)), ?_⟩
  change (Measure.infinitePi (fun _ : Fin d => QueueInput.routingInputLaw (Address d) p)).map
    (fun marks s => StationaryRouting.shiftFamily (marks s) (fun _ => if s.val = 0 then 1 else 0)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => StationaryRouting.measurable_shiftFamily _)]
  simp_rw [(StationaryRouting.shiftFamily_preserving (Address d) p _).map_eq]
  rfl

theorem ordinary_preserving (d : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (Prod.map (@StationaryCouplingBase.external d) (positiveRouting d))
      ((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
        (RatedButterfly.routingLaw d p))
      ((Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw d p)) :=
by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact (NativePoissonFuture.external_preserving d hr).prod (positiveRouting_preserving d p)

def componentRouting (k : ℕ) (fixed : ButterflyDecomposition.Component (k + 1) 1 k)
    (marks : Fin k → Marks (k + 1)) : Fin k → Marks k :=
  fun s v => marks s (ButterflyDecomposition.assemble fixed v)

theorem componentRouting_preserving (k : ℕ) (fixed : ButterflyDecomposition.Component (k + 1) 1 k)
    (p : unitInterval) :
    MeasurePreserving (componentRouting k fixed) (tailLaw (k + 1) k p) (RatedButterfly.routingLaw k p) := by
  have hRow := ButterflyComponentLaws.source_law (show 1 + k ≤ k + 1 by omega) fixed
    (QueueInput.inputLaw (bernoulliMeasure true false p))
  refine ⟨measurable_pi_iff.mpr (fun s => hRow.measurable.comp (measurable_pi_apply s)), ?_⟩
  change (Measure.infinitePi (fun _ : Fin k => QueueInput.routingInputLaw (Address (k + 1)) p)).map
    (fun marks s => ButterflyComponentLaws.restrictSources fixed (marks s)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => hRow.measurable)]
  simp only [QueueInput.routingInputLaw]
  simp_rw [hRow.map_eq]
  rfl

theorem component_preserving (k : ℕ) (fixed : ButterflyDecomposition.Component (k + 1) 1 k)
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (fun pair => ((sourceTail k pair).1, componentRouting k fixed (sourceTail k pair).2))
      ((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p))
      ((LCFSRoutedLayer.law (Address (k + 1)) rate p).prod (RatedButterfly.routingLaw k p)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  have : IsProbabilityMeasure (LCFSRoutedLayer.law (Address (k + 1)) rate p) := by
    unfold LCFSRoutedLayer.law
    infer_instance
  exact ((MeasurePreserving.id _).prod (componentRouting_preserving k fixed p)).comp
    (sourceTail_preserving k hr p)

/-- Exact first-queue input identification for every switch and port,
jointly on the original source and entire routing-array space. -/
theorem ae_first_inputs (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    ∀ᵐ pair ∂((Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)).prod
      (RatedButterfly.routingLaw (k + 1) p)), ∀ v : Address (k + 1), ∀ port : Bool,
      FifoLayerAccounting.routed (StationaryCouplingBase.external pair.1)
        (positiveRouting (k + 1) pair.2 0) v port =
          LCFSFinitePopulation.arrival (RoutedPoissonWindows.input port ((sourceTail k pair).1 v)) 1 := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  apply ae_all_iff.mpr
  intro v
  apply ae_all_iff.mpr
  intro port
  have hPair := (measurePreserving_eval_infinitePi
    (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate) v).prod
      ((measurePreserving_eval_infinitePi
        (fun _ : Address (k + 1) => QueueInput.inputLaw (bernoulliMeasure true false p)) v).comp
          (measurePreserving_eval_infinitePi
            (fun _ : Fin (k + 1) => QueueInput.routingInputLaw (Address (k + 1)) p) 0))
  filter_upwards [hPair.quasiMeasurePreserving.ae (RoutedPositivePoints.ae_selected_eq_decoded hr p hp hp' port)]
    with pair hPair
  change NatRoutingPoints.select (NativePoissonFuture.future (pair.1 v))
    (fun n => pair.2 0 v ((n : ℤ) + 1)) port = _
  have hMarks : (fun n : ℕ => pair.2 0 v ((n : ℤ) + 1)) =
      (fun n : ℕ => pair.2 0 v (1 + (n : ℤ))) := by funext n; rw [add_comm (n : ℤ) 1]
  rw [hMarks]
  exact hPair
end ButterflyQueues.FirstLevelSourceLaw
