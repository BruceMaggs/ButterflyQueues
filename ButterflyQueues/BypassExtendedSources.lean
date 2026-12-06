module
public import ButterflyQueues.FirstLevelSourceLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassExtendedSources
open Butterfly TailCoupling
variable {d : ℕ}
abbrev Sources (d : ℕ) := Address d → BilateralRenewal.Gaps × ℝ
abbrev Routing (d : ℕ) := Fin (d + 1) → Marks d

def sourceTail (pair : Sources d × Routing d) :
    LCFSRoutedLayer.Sample (Address d) × (Fin d → Marks d) :=
  (StationaryCouplingBase.sources (pair.1, pair.2 0), fun s => pair.2 s.succ)

theorem sourceTail_preserving {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (@sourceTail d)
      ((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
        (FirstLevelSourceLaw.tailLaw d (d + 1) p))
      ((LCFSRoutedLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw d p)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  let μ := Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)
  let ν := QueueInput.routingInputLaw (Address d) p
  let η := FirstLevelSourceLaw.tailLaw d d p
  have hSplit := (MeasurePreserving.id μ).prod (FirstLevelSourceLaw.splitFirst_preserving d d p)
  have hAssoc := (measurePreserving_prodAssoc μ ν η).symm MeasurableEquiv.prodAssoc
  have : IsProbabilityMeasure (StationaryCouplingBase.rawLaw d rate p) := by
    unfold StationaryCouplingBase.rawLaw
    infer_instance
  have hSource := (StationaryCouplingBase.sources_preserving d hr p).prod (MeasurePreserving.id η)
  convert hSource.comp (hAssoc.comp hSplit) using 1
  · funext pair
    simp only [Function.comp_apply, Prod.map_apply, id_eq, FirstLevelSourceLaw.splitFirst_apply]
    rfl
  · rfl

def firstMarks (marks : Routing d) : Fin d → Marks d :=
  FirstLevelSourceLaw.positiveRouting d (fun s => marks s.castSucc)

theorem firstMarks_preserving (p : unitInterval) :
    MeasurePreserving (@firstMarks d) (FirstLevelSourceLaw.tailLaw d (d + 1) p)
      (RatedButterfly.routingLaw d p) := by
  have hm : MeasurePreserving (fun marks : Routing d => fun s : Fin d => marks s.castSucc)
      (FirstLevelSourceLaw.tailLaw d (d + 1) p) (RatedButterfly.routingLaw d p) := by
    refine ⟨measurable_pi_iff.mpr (fun s => measurable_pi_apply s.castSucc), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (Fin.castSucc_injective d)
  exact (FirstLevelSourceLaw.positiveRouting_preserving d p).comp hm

theorem ordinary_preserving {rate : NNReal} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving (Prod.map (@StationaryCouplingBase.external d) firstMarks)
      ((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
        (FirstLevelSourceLaw.tailLaw d (d + 1) p))
      ((Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw d p)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  exact (NativePoissonFuture.external_preserving d hr).prod (firstMarks_preserving p)

theorem ae_first_inputs {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hd : 0 < d) :
    ∀ᵐ pair ∂((Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)).prod
      (FirstLevelSourceLaw.tailLaw d (d + 1) p)), ∀ v : Address d, ∀ port : Bool,
      FifoLayerAccounting.routed (StationaryCouplingBase.external pair.1)
        (firstMarks pair.2 ⟨0, hd⟩) v port =
          LCFSFinitePopulation.arrival (RoutedPoissonWindows.input port ((sourceTail pair).1 v)) 1 := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  apply ae_all_iff.mpr
  intro v
  apply ae_all_iff.mpr
  intro port
  have hPair := (measurePreserving_eval_infinitePi
    (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate) v).prod
      ((measurePreserving_eval_infinitePi
        (fun _ : Address d => QueueInput.inputLaw (bernoulliMeasure true false p)) v).comp
          (measurePreserving_eval_infinitePi
            (fun _ : Fin (d + 1) => QueueInput.routingInputLaw (Address d) p) 0))
  filter_upwards [hPair.quasiMeasurePreserving.ae (RoutedPositivePoints.ae_selected_eq_decoded hr p hp hp' port)]
    with pair hPair
  change NatRoutingPoints.select (NativePoissonFuture.future (pair.1 v))
    (fun n => pair.2 0 v ((n : ℤ) + 1)) port = _
  have hMarks : (fun n : ℕ => pair.2 0 v ((n : ℤ) + 1)) =
      (fun n : ℕ => pair.2 0 v (1 + (n : ℤ))) := by funext n; rw [add_comm (n : ℤ) 1]
  rw [hMarks]
  exact hPair

end ButterflyQueues.BypassExtendedSources
