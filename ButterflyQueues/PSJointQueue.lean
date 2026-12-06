module
public import ButterflyQueues.PSFutureInput
public import ButterflyQueues.PSCycleInput
public import ButterflyQueues.PoissonSourceDecoder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSJointQueue
open PSServiceDynamics (State)
open LCFSCycles (arrivalProcess departureProcess)

def stateFromInput (t : ℝ) (μ : Measure ℝ) : State :=
  PSStationaryState.current (PoissonSourceDecoder.decode μ).1 ((PoissonSourceDecoder.decode μ).2 + t)

theorem measurable_stateFromInput (t : ℝ) : Measurable (stateFromInput t) :=
  PSStationaryState.measurable_current.comp ((PoissonSourceDecoder.measurable_decode.fst).prodMk
    (PoissonSourceDecoder.measurable_decode.snd.add_const t))

def inputObservation (μ : Measure ℝ) : PSStationaryState.Observation := (μ, fun t => stateFromInput t μ)

theorem measurable_inputObservation : Measurable inputObservation :=
  measurable_id.prodMk (measurable_pi_iff.mpr measurable_stateFromInput)

theorem inputObservation_preserving {rate : NNReal} (hr : 0 < rate) :
    MeasurePreserving inputObservation (EquilibriumExponential.sourceLaw rate) (PSStationaryState.law rate) := by
  have hp : MeasurePreserving PSStationaryState.observe (PoissonOriginCalibration.samplingLaw rate)
      (PSStationaryState.law rate) := ⟨PSStationaryState.measurable_observe, PSStationaryState.samplingLaw_map_observe rate⟩
  have he := hp.comp (PoissonSourceDecoder.decode_preserving hr)
  refine ⟨measurable_inputObservation, ?_⟩
  refine (Measure.map_congr ?_).trans he.map_eq
  filter_upwards [PoissonSourceDecoder.state_decode_ae hr] with μ hμ
  apply Prod.ext
  · exact hμ.symm
  · rfl

abbrev JointObservation := Measure (ℝ × ℝ) × (ℝ → State)

def joinPath (path : Measure (ℝ × ℝ)) : JointObservation :=
  (path, fun t => stateFromInput t (arrivalProcess path))

theorem measurable_joinPath : Measurable joinPath := measurable_id.prodMk
  (measurable_pi_iff.mpr (fun t => (measurable_stateFromInput t).comp LCFSCycles.measurable_arrivalProcess))

def law (rate : NNReal) : Measure JointObservation := (PSCycles.pathLaw rate).map joinPath

theorem law_probability {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (law rate) := by
  letI := PSCycles.pathLaw_probability hr hRate
  unfold law
  infer_instance

def eraseDepartures (o : JointObservation) : PSStationaryState.Observation := (arrivalProcess o.1, o.2)

theorem measurable_eraseDepartures : Measurable eraseDepartures :=
  (LCFSCycles.measurable_arrivalProcess.comp measurable_fst).prodMk measurable_snd

theorem path_marginal (rate : NNReal) : (law rate).map Prod.fst = PSCycles.pathLaw rate := by
  rw [law, Measure.map_map measurable_fst measurable_joinPath]
  change (PSCycles.pathLaw rate).map id = _
  exact Measure.map_id

theorem input_state_preserving {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving eraseDepartures (law rate) (PSStationaryState.law rate) := by
  refine ⟨measurable_eraseDepartures, ?_⟩
  rw [law, Measure.map_map measurable_eraseDepartures measurable_joinPath]
  have hc : eraseDepartures ∘ joinPath = inputObservation ∘ arrivalProcess := rfl
  rw [hc, ← Measure.map_map measurable_inputObservation LCFSCycles.measurable_arrivalProcess]
  rw [(PSCycleInput.arrivals_law hr hRate).map_eq, (inputObservation_preserving hr).map_eq]

def state (t : ℝ) (o : JointObservation) : State := o.2 t
def arrivals (o : JointObservation) : Measure ℝ := arrivalProcess o.1
def departures (o : JointObservation) : Measure ℝ := departureProcess o.1

theorem measurable_state (t : ℝ) : Measurable (state t) := (measurable_pi_apply t).comp measurable_snd
theorem measurable_arrivals : Measurable arrivals := LCFSCycles.measurable_arrivalProcess.comp measurable_fst
theorem measurable_departures : Measurable departures := LCFSCycles.measurable_departureProcess.comp measurable_fst

theorem future_input {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IndepFun (state 0) (PoissonDeparture.future ∘ arrivals) (law rate) := by
  letI := law_probability hr hRate
  letI := PSStationaryState.law_probability hr
  exact PoissonDeparture.indep_precomp_preserving
    ((measurable_pi_apply (0 : ℝ)).comp measurable_snd)
    (PoissonDeparture.measurable_future.comp measurable_fst) (PSFutureInput.law_future_input hr)
    eraseDepartures (input_state_preserving hr hRate)

theorem poisson_input {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson arrivals rate (law rate) :=
  (PSCycleInput.poisson_arrivals hr hRate).precomp Prod.fst ⟨measurable_fst, path_marginal rate⟩

theorem poisson_output {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    PoissonDeparture.IsPoisson departures rate (law rate) :=
  (PSCycleInput.poisson_departures hr hRate).precomp Prod.fst ⟨measurable_fst, path_marginal rate⟩

theorem input_state_covariant {rate : NNReal} (hr : 0 < rate) (t : ℝ) :
    ∀ᵐ μ ∂EquilibriumExponential.sourceLaw rate,
      stateFromInput t μ = stateFromInput 0 (BilateralRenewal.moveOrigin t μ) := by
  have hGraph : MeasurableSet {p : State × Measure ℝ | p.1 = stateFromInput 0 p.2} :=
    LCFSStationaryReconstruction.measurableSet_state_eq measurable_fst
      ((measurable_stateFromInput 0).comp measurable_snd)
  have hGraph0 : ∀ᵐ o ∂PSStationaryState.law rate, o.2 0 = stateFromInput 0 o.1 := by
    rw [← (inputObservation_preserving hr).map_eq]
    apply (ae_map_iff measurable_inputObservation.aemeasurable
      (LCFSStationaryReconstruction.measurableSet_state_eq
        ((measurable_pi_apply (0 : ℝ)).comp measurable_snd)
        ((measurable_stateFromInput 0).comp measurable_fst))).mpr
    exact Eventually.of_forall (fun μ => rfl)
  have hAt := (PSStationaryState.joint_state_source_stationary hr t).symm.ae_snd hGraph hGraph0
  exact (inputObservation_preserving hr).quasiMeasurePreserving.ae hAt

def pathState (t : ℝ) (path : Measure (ℝ × ℝ)) : State := stateFromInput t (arrivalProcess path)

theorem measurable_pathState (t : ℝ) : Measurable (pathState t) :=
  (measurable_stateFromInput t).comp LCFSCycles.measurable_arrivalProcess

def pathSnapshot (t : ℝ) (path : Measure (ℝ × ℝ)) : State × Measure ℝ × Measure ℝ :=
  (pathState t path, QuasiReversibleNode.centered t (arrivalProcess path),
    QuasiReversibleNode.centered t (departureProcess path))

theorem path_stationary {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (t : ℝ) :
    IdentDistrib (pathSnapshot t) (fun p => (pathState 0 p, arrivalProcess p, departureProcess p))
      (PSCycles.pathLaw rate) (PSCycles.pathLaw rate) := by
  let F : Measure (ℝ × ℝ) → State × Measure ℝ × Measure ℝ :=
    fun p => (pathState 0 p, arrivalProcess p, departureProcess p)
  have hF : Measurable F := (measurable_pathState 0).prodMk
    (LCFSCycles.measurable_arrivalProcess.prodMk LCFSCycles.measurable_departureProcess)
  have hShift : IdentDistrib (F ∘ LCFSCycles.moveOrigin t) F (PSCycles.pathLaw rate) (PSCycles.pathLaw rate) := by
    refine ⟨(hF.comp (LCFSCycles.measurable_moveOrigin t)).aemeasurable, hF.aemeasurable, ?_⟩
    rw [← Measure.map_map hF (LCFSCycles.measurable_moveOrigin t), (PSCycles.pathLaw_stationary hr hRate t).map_eq]
  have hEq : (F ∘ LCFSCycles.moveOrigin t) =ᵐ[PSCycles.pathLaw rate] pathSnapshot t := by
    filter_upwards [(PSCycleInput.arrivals_law hr hRate).quasiMeasurePreserving.ae (input_state_covariant hr t)] with p hp
    have hInput := ConcreteLCFSNode.arrival_centered t p
    have hOutput := ConcreteLCFSNode.departure_centered t p
    change (pathState 0 (LCFSCycles.moveOrigin t p), arrivalProcess (LCFSCycles.moveOrigin t p),
      departureProcess (LCFSCycles.moveOrigin t p)) = _
    rw [hInput, hOutput]
    apply Prod.ext
    · change stateFromInput 0 (arrivalProcess (LCFSCycles.moveOrigin t p)) = stateFromInput t (arrivalProcess p)
      rw [hInput]
      exact hp.symm
    · rfl
  exact (IdentDistrib.of_ae_eq hShift.aemeasurable_fst hEq).symm.trans hShift

theorem path_future_input {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IndepFun (pathState 0) (PoissonDeparture.future ∘ arrivalProcess) (PSCycles.pathLaw rate) := by
  letI := PSCycles.pathLaw_probability hr hRate
  letI := PSStationaryState.law_probability hr
  exact PoissonDeparture.indep_precomp_preserving
    ((measurable_pi_apply (0 : ℝ)).comp measurable_snd)
    (PoissonDeparture.measurable_future.comp measurable_fst) (PSFutureInput.law_future_input hr)
    (inputObservation ∘ arrivalProcess) ((inputObservation_preserving hr).comp (PSCycleInput.arrivals_law hr hRate))

/-- The stationary cycle path is equipped with its causal source-driven
full PS residual state. Past-output independence is certified separately. -/
def queue (rate : NNReal) (hr : 0 < rate) (hRate : (rate : ℝ) < 1) : QuasiReversibleNode.Queue rate where
  State := State
  Sample := Measure (ℝ × ℝ)
  law := PSCycles.pathLaw rate
  probability := PSCycles.pathLaw_probability hr hRate
  state := pathState
  measurable_state := measurable_pathState
  population := List.length
  measurable_population := FiniteListSpace.measurable_length
  arrivals := arrivalProcess
  departures := departureProcess
  measurable_arrivals := LCFSCycles.measurable_arrivalProcess
  measurable_departures := LCFSCycles.measurable_departureProcess
  poisson_input := PSCycleInput.poisson_arrivals hr hRate
  stationary := path_stationary hr hRate
end ButterflyQueues.PSJointQueue