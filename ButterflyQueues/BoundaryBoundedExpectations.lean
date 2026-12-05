module
public import ButterflyQueues.BoundaryProtocol
public import ButterflyQueues.BoundedCouplingExpectations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BoundaryBoundedExpectations
open Butterfly TailCoupling BilateralButterflyConstruction

def emptyInitial (d : ℕ) : BoundaryProtocol.Configuration d := fun _ _ _ => InitialQueue.empty

def embed (d : ℕ) (sources : Sources d) : BoundaryProtocol.Noise d := (emptyInitial d, sources)

theorem embed_preserving (d : ℕ) {rate : NNReal} (hr : 0 < rate) (active : Bool) :
    MeasurePreserving (embed d) (sourceLaw d rate (BoundaryInputs.routingParameter active))
      (BoundaryProtocol.law rate active (Measure.dirac (emptyInitial d))) := by
  have := sourceLaw_probability d hr (BoundaryInputs.routingParameter active)
  refine ⟨measurable_const.prodMk measurable_id, ?_⟩
  change (sourceLaw d rate (BoundaryInputs.routingParameter active)).map (Prod.mk (emptyInitial d)) =
    (Measure.dirac (emptyInitial d)).prod (sourceLaw d rate (BoundaryInputs.routingParameter active))
  rw [Measure.dirac_prod]

/-- Strong boundary coupling transfers every bounded measurable
snapshot observation, including discontinuous packet-count cutoffs. -/
theorem observation_limit (d : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (φ : (Arc d → ℝ) → ℝ) (hφ : Measurable φ)
    (K : ℝ) (hBound : ∀ state, ‖φ state‖ ≤ K) :
    Tendsto (fun n : ℕ => ∫ sources, φ (BoundaryProtocol.snapshot active (n : ℝ) (embed d sources))
      ∂sourceLaw d rate (BoundaryInputs.routingParameter active)) atTop
      (𝓝 (∫ cfg, φ (BoundarySnapshot.snapshot active 0 cfg)
        ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active))) := by
  have := sourceLaw_probability d hr (BoundaryInputs.routingParameter active)
  have hConfig : MeasurePreserving (@configuration d)
      (sourceLaw d rate (BoundaryInputs.routingParameter active))
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) :=
    ⟨measurable_configuration d, sourceLaw_map_configuration d hr _⟩
  have hId : IdentDistrib (@configuration d) id (sourceLaw d rate (BoundaryInputs.routingParameter active))
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
    refine ⟨hConfig.measurable.aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact hConfig.map_eq
  apply BoundedCouplingExpectations.observation_tendsto
    (sourceLaw d rate (BoundaryInputs.routingParameter active))
    (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active))
    (fun n sources => BoundaryProtocol.snapshot active (n : ℝ) (embed d sources))
    (fun n sources => BoundarySnapshot.snapshot active (n : ℝ) (configuration sources))
    (BoundarySnapshot.snapshot active 0)
    (fun n => (BoundaryProtocol.measurable_snapshot active (n : ℝ)).comp (embed_preserving d hr active).measurable)
    (fun n => (hId.comp (BoundarySnapshot.measurable_snapshot active (n : ℝ))).trans
      (BoundarySnapshot.snapshot_identDistrib hr active (n : ℝ))) ?_ φ hφ K hBound
  filter_upwards [(embed_preserving d hr active).quasiMeasurePreserving.ae
    (BoundaryProtocol.ae_matches hr hRate active (Measure.dirac (emptyInitial d)))] with sources hSource
  exact (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hSource
end ButterflyQueues.BoundaryBoundedExpectations
