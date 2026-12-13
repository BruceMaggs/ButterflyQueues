module
public import ButterflyQueues.SlottedBoundaryRecords
public import ButterflyQueues.SlottedPhysicalService
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedBoundaryLaw
open Butterfly SlottedTime

 def sources {d : ℕ} (active : Bool) (cfg : StationaryFirstMerge.Configuration d) : Address d → Measure ℝ :=
  fun v => (cfg v active).map Prod.fst

 theorem sources_preserving {d : ℕ} {rate : NNReal} (hr : 0 < rate) (active : Bool) :
    MeasurePreserving (@sources d active) (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active))
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) := by
  have := StationaryFirstLevel.law_probability hr (BoundaryInputs.routingParameter active)
  refine ⟨measurable_pi_iff.mpr (fun v => (Measure.measurable_map _ measurable_fst).comp
    ((measurable_pi_apply active).comp (measurable_pi_apply v))), ?_⟩
  have hMap := Measure.infinitePi_map_pi
    (fun _ : Address d => StationaryFirstLevel.law rate (BoundaryInputs.routingParameter active))
    (fun _ => (SlottedBoundaryRecords.first_source_preserving hr active).measurable)
  change (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)).map
    (fun cfg v => (cfg v active).map Prod.fst) = _
  unfold StationaryFirstMerge.law
  rw [hMap]
  simp_rw [(SlottedBoundaryRecords.first_source_preserving hr active).map_eq]

 def constantRouting (d : ℕ) (active : Bool) : Fin d → TailCoupling.Marks d := fun _ _ _ => active

 theorem routing_dirac (d : ℕ) (active : Bool) :
    RatedButterfly.routingLaw d (BoundaryInputs.routingParameter active) = Measure.dirac (constantRouting d active) := by
  have hBern : bernoulliMeasure true false (BoundaryInputs.routingParameter active) = Measure.dirac active := by
    cases active <;> simp [BoundaryInputs.routingParameter]
  simp only [RatedButterfly.routingLaw, QueueInput.routingInputLaw, QueueInput.inputLaw, hBern,
    Measure.infinitePi_dirac]
  rfl

 @[simp] theorem rounded_zero (c : Clock) (input : Bool) :
    SlottedStationaryRecords.rounded c input (0 : Measure LittleLaw.PacketMark) = 0 := Measure.map_zero _

 theorem root_births {d : ℕ} (active : Bool) (c : Clock) (cfg : StationaryFirstMerge.Configuration d) (v : Address d) :
    (SlottedBoundaryRecords.records c active cfg 0 v false).map Prod.fst +
      (SlottedBoundaryRecords.records c active cfg 0 v true).map Prod.fst = sources active cfg v := by
  cases active <;> simp [SlottedBoundaryRecords.records, BoundarySnapshot.events,
    sources, SlottedPhysicalService.input_births]

/-- Degenerate routing still has the prescribed full product law; all marks
are deterministic, while external source processes remain independent Poisson. -/
theorem input_and_routing_law {d : ℕ} {rate : NNReal} (hr : 0 < rate) (active : Bool) (c : Clock) :
    MeasurePreserving
      (fun cfg : StationaryFirstMerge.Configuration d =>
        ((fun v : Address d => (SlottedBoundaryRecords.records c active cfg 0 v false).map Prod.fst +
          (SlottedBoundaryRecords.records c active cfg 0 v true).map Prod.fst), constantRouting d active))
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active))
      ((Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)).prod
        (RatedButterfly.routingLaw d (BoundaryInputs.routingParameter active))) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hp := sources_preserving (d := d) hr active
  have he : (fun cfg : StationaryFirstMerge.Configuration d =>
      ((fun v : Address d => (SlottedBoundaryRecords.records c active cfg 0 v false).map Prod.fst +
        (SlottedBoundaryRecords.records c active cfg 0 v true).map Prod.fst), constantRouting d active)) =
      (fun cfg => (sources active cfg, constantRouting d active)) := by
    funext cfg
    exact Prod.ext (funext (root_births active c cfg)) rfl
  rw [he]
  refine ⟨hp.measurable.prodMk measurable_const, ?_⟩
  rw [routing_dirac, Measure.prod_dirac]
  exact (Measure.map_map (measurable_id.prodMk measurable_const) hp.measurable).symm.trans
    (congrArg (fun μ => μ.map (fun s => (s, constantRouting d active))) hp.map_eq)

/-- The empty source process at rate zero is coupled to the original full
routing law, for every routing parameter, rather than discarding the noise. -/
theorem zero_input_and_routing_law (d : ℕ) (p : unitInterval) :
    MeasurePreserving (fun marks : Fin d → TailCoupling.Marks d => ((fun _ : Address d => (0 : Measure ℝ)), marks))
      (RatedButterfly.routingLaw d p)
      ((Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw 0)).prod (RatedButterfly.routingLaw d p)) := by
  refine ⟨measurable_const.prodMk measurable_id, ?_⟩
  have hEmpty : Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw 0) =
      Measure.dirac (fun _ : Address d => (0 : Measure ℝ)) := by
    simp [EquilibriumExponential.sourceLaw]
  rw [hEmpty, Measure.dirac_prod]

end ButterflyQueues.SlottedBoundaryLaw


