module
public import ButterflyQueues.SourcePoissonProcess
public import ButterflyQueues.LCFSFutureInput
public import ButterflyQueues.QuasiReversibleNode

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.ConcreteLCFSNode
open LCFSSourcePaths LCFSCycles QuasiReversibleNode

def state (t : ℝ) (observation : JointObservation) : LCFSResidualStack.State := observation.2 t
def arrivals (observation : JointObservation) : Measure ℝ := arrivalProcess observation.1
def departures (observation : JointObservation) : Measure ℝ := departureProcess observation.1

theorem measurable_state (t : ℝ) : Measurable (state t) :=
  (measurable_pi_apply t).comp measurable_snd
theorem measurable_arrivals : Measurable arrivals := measurable_arrivalProcess.comp measurable_fst
theorem measurable_departures : Measurable departures := measurable_departureProcess.comp measurable_fst

theorem arrivals_law {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving arrivals (jointLaw rate) (EquilibriumExponential.sourceLaw rate) := by
  refine ⟨measurable_arrivals, ?_⟩
  change (jointLaw rate).map (arrivalProcess ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_arrivalProcess measurable_fst, jointLaw_path_marginal,
    law_arrival_marginal hr]

theorem poisson_input {rate : ℝ≥0} (hr : 0 < rate) :
    PoissonDeparture.IsPoisson arrivals rate (jointLaw rate) :=
  (SourcePoissonProcess.isPoisson rate).precomp arrivals (arrivals_law hr)

theorem poisson_output {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson departures rate (jointLaw rate) :=
  (SourcePoissonProcess.lcfs_departures hr hRate).precomp Prod.fst
    ⟨measurable_fst, jointLaw_path_marginal rate⟩

theorem arrival_centered (t : ℝ) (path : Measure Event) :
    arrivalProcess (moveOrigin t path) = centered t (arrivalProcess path) := by
  unfold arrivalProcess moveOrigin centered
  rw [Measure.map_map measurable_fst (measurable_moveEvent t),
    Measure.map_map (show Measurable (fun s : ℝ => s - t) from measurable_id.sub_const t) measurable_fst]
  rfl

theorem departure_centered (t : ℝ) (path : Measure Event) :
    departureProcess (moveOrigin t path) = centered t (departureProcess path) := by
  unfold departureProcess moveOrigin centered
  rw [Measure.map_map measurable_snd (measurable_moveEvent t),
    Measure.map_map (show Measurable (fun s : ℝ => s - t) from measurable_id.sub_const t) measurable_snd]
  rfl

def snapshot (t : ℝ) (observation : JointObservation) :
    LCFSResidualStack.State × Measure ℝ × Measure ℝ :=
  (state t observation, centered t (arrivals observation), centered t (departures observation))

theorem stationary {rate : ℝ≥0} (hr : 0 < rate) (t : ℝ) :
    IdentDistrib (snapshot t) (fun observation => (state 0 observation, arrivals observation, departures observation))
      (jointLaw rate) (jointLaw rate) := by
  let F (observation : JointObservation) := (state 0 observation, arrivals observation, departures observation)
  have hF : Measurable F := (measurable_state 0).prodMk (measurable_arrivals.prodMk measurable_departures)
  have hComp : F ∘ jointMove t = snapshot t := by
    funext observation
    simp only [F, Function.comp_apply, state, jointMove, zero_add, snapshot,
      arrivals, departures, arrival_centered, departure_centered]
  refine ⟨?_, hF.aemeasurable, ?_⟩
  · rw [← hComp]
    exact (hF.comp (measurable_jointMove t)).aemeasurable
  · rw [← hComp, ← Measure.map_map hF (measurable_jointMove t), (jointLaw_stationary hr t).map_eq]

/-- The concrete stationary source-driven LCFS-PR queue with its entire
residual stack as state. Quasi-reversibility is certified separately. -/
def queue (rate : ℝ≥0) (hr : 0 < rate) : Queue rate where
  State := LCFSResidualStack.State
  Sample := JointObservation
  law := jointLaw rate
  probability := jointLaw_probability hr
  state := state
  measurable_state := measurable_state
  population := List.length
  measurable_population := FiniteListSpace.measurable_length
  arrivals := arrivals
  departures := departures
  measurable_arrivals := measurable_arrivals
  measurable_departures := measurable_departures
  poisson_input := poisson_input hr
  stationary := stationary hr

theorem future_input {rate : ℝ≥0} (hr : 0 < rate) :
    IndepFun ((queue rate hr).state 0) (PoissonDeparture.future ∘ (queue rate hr).arrivals)
      (queue rate hr).law := LCFSFutureInput.joint_future_input hr

end ButterflyQueues.ConcreteLCFSNode
