module
public import ButterflyQueues.FiniteListFold

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSFiniteReconstruction
open LCFSResidualStack LCFSArrivalReplay

def update (current : ℝ≥0 × State) (arrival : ℝ≥0) : ℝ≥0 × State :=
  (arrival, arrive (arrival - current.1) current.2)

theorem measurable_update : Measurable (fun p : (ℝ≥0 × State) × ℝ≥0 => update p.1 p.2) :=
  measurable_snd.prodMk (LCFSResidualStack.measurable_arrive.comp
    ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd))

theorem driven_eq_fold (clock : ℝ≥0) (initial : State) (arrivals : List ℝ≥0) (endpoint : ℝ≥0) :
    driven clock initial arrivals endpoint =
      serve (endpoint - (arrivals.foldl update (clock, initial)).1)
        (arrivals.foldl update (clock, initial)).2 := by
  induction arrivals generalizing clock initial with
  | nil => rfl
  | cons time rest ih => exact ih time (arrive (time - clock) initial)

abbrev Input := (ℝ≥0 × State) × (List ℝ≥0 × ℝ≥0)

theorem measurable_driven : Measurable (fun p : Input => driven p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hFold := (FiniteListFold.measurable_fold update measurable_update).comp
    (measurable_fst.prodMk measurable_snd.fst : Measurable (fun p : Input => (p.1, p.2.1)))
  have hMeas := LCFSResidualStack.measurable_serve.comp ((measurable_snd.snd.sub hFold.fst).prodMk hFold.snd)
  have hEq : (fun p : Input => driven p.1.1 p.1.2 p.2.1 p.2.2) =
      (fun p => serve (p.2.2 - (p.2.1.foldl update p.1).1) (p.2.1.foldl update p.1).2) :=
    funext (fun p => driven_eq_fold _ _ _ _)
  rw [hEq]
  exact hMeas

/-- Empty-start queue replay read directly from a finite arrival point
measure. Invalid inputs use the decoder's measurable fallback. -/
def reconstruct (T : ℝ≥0) (μ : Measure ℝ) : State :=
  driven 0 [] ((FinitePointDecoder.decode μ).map Real.toNNReal) T

theorem measurable_reconstruct (T : ℝ≥0) : Measurable (reconstruct T) := by
  have hList : Measurable (fun μ : Measure ℝ => (FinitePointDecoder.decode μ).map Real.toNNReal) :=
    FiniteListSpace.measurable_map _ FinitePointDecoder.measurable_decode _
      (measurable_real_toNNReal.comp measurable_snd)
  exact measurable_driven.comp ((measurable_const.prodMk measurable_const).prodMk
    (hList.prodMk measurable_const))

/-- The measurable reconstruction agrees with the entire stack of an
actual regular finite trace, without a supplied enumeration of arrivals. -/
theorem reconstruct_trace {actions : List LCFSStackReversal.Action} {final : State}
    (hTrace : LCFSRegularTrace.REvolution [] actions final) (hFinal : LCFSRegularTrace.Interior final) :
    reconstruct (LCFSStackReversal.elapsed actions)
      (FiniteCounting.counting (observedArrivals (LCFSTimedReversal.observe 0 actions))) = final := by
  unfold reconstruct
  have hSorted := observed_sorted (0 : ℝ≥0) actions
  simp only [NNReal.coe_zero] at hSorted
  rw [FinitePointDecoder.decode_counting _ hSorted]
  have hTimes := observed_times (0 : ℝ≥0) actions
  simp only [NNReal.coe_zero] at hTimes
  rw [hTimes, List.map_map]
  have hId : Real.toNNReal ∘ (fun t : ℝ≥0 => (t : ℝ)) = id := funext (fun _ => Real.toNNReal_coe)
  rw [hId, List.map_id]
  have hReplay := replay_eq_driven [] 0 actions (by rfl)
  rw [zero_add] at hReplay
  rw [← hReplay]
  have hActual := hTrace.replay
  change LCFSRegularTrace.replay [] actions = serve 0 final at hActual
  rw [hActual, hFinal.normalize]

/-- Reflected future departures within a bounded window, ready to serve
as arrivals for a reverse queue. -/
def windowInput (T : ℝ≥0) (μ : Measure ℝ) : Measure ℝ :=
  (μ.restrict (Set.Ioc 0 (T : ℝ))).map (fun t : ℝ => (T : ℝ) - t)

theorem measurable_windowInput (T : ℝ≥0) : Measurable (windowInput T) := by
  have hRestrict : Measurable (fun μ : Measure ℝ => μ.restrict (Set.Ioc 0 (T : ℝ))) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simpa only [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioc)
  exact (Measure.measurable_map _ (measurable_const.sub measurable_id)).comp hRestrict

def windowState (T : ℝ≥0) (μ : Measure ℝ) : State :=
  LCFSStackReversal.flip (reconstruct T (windowInput T μ))

theorem measurable_windowState (T : ℝ≥0) : Measurable (windowState T) :=
  LCFSStackReversal.measurable_flip.comp ((measurable_reconstruct T).comp (measurable_windowInput T))

theorem window_future (T : ℝ≥0) (μ : Measure ℝ) : windowState T (PoissonDeparture.future μ) = windowState T μ := by
  have hSub : Set.Ioc 0 (T : ℝ) ⊆ Set.Ioi 0 := fun _ hx => hx.1
  unfold windowState windowInput PoissonDeparture.future
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hSub]

/-- Every bounded reverse reconstruction of the actual stationary queue
is independent of its complete past departure process. -/
theorem reconstruction_past_independent {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (T : ℝ≥0) :
    IndepFun (fun observation : LCFSSourcePaths.JointObservation => windowState T (ConcreteLCFSNode.departures observation))
      (fun observation => PoissonDeparture.past (ConcreteLCFSNode.departures observation))
      (LCFSSourcePaths.jointLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have := LCFSSourcePaths.jointLaw_probability hr
  have hDep : MeasurePreserving ConcreteLCFSNode.departures (LCFSSourcePaths.jointLaw rate)
      (EquilibriumExponential.sourceLaw rate) := by
    refine ⟨ConcreteLCFSNode.measurable_departures, ?_⟩
    change (LCFSSourcePaths.jointLaw rate).map (LCFSCycles.departureProcess ∘ Prod.fst) = _
    rw [← Measure.map_map LCFSCycles.measurable_departureProcess measurable_fst,
      LCFSSourcePaths.jointLaw_path_marginal, ExponentialSourceReversal.lcfs_departure_source_law hr hRate]
  have hInd := PoissonDeparture.indep_precomp_preserving PoissonDeparture.measurable_past
    PoissonDeparture.measurable_future (ExponentialIndependentIncrements.source_past_future_independent hr)
    ConcreteLCFSNode.departures hDep
  have h := hInd.symm.comp (measurable_windowState T) measurable_id
  apply h.congr
  · exact Filter.Eventually.of_forall (fun observation => window_future T (ConcreteLCFSNode.departures observation))
  · exact Filter.Eventually.of_forall (fun _ => rfl)


def observedDepartures (events : List LCFSTimedReversal.Event) : List ℝ :=
  events.filterMap (fun event => if event.2 then none else some event.1)

theorem reflected_arrivals (L : ℝ) (events : List LCFSTimedReversal.Event) :
    observedArrivals (events.reverse.map (LCFSTimedReversal.reflect L)) =
      (observedDepartures events).reverse.map (fun t => L - t) := by
  simp only [observedArrivals, observedDepartures, List.filterMap_map, List.filterMap_reverse,
    List.map_reverse, List.map_filterMap]
  congr 1
  apply congrArg (fun f => events.filterMap f)
  funext event
  rcases event with ⟨t, b⟩
  cases b <;> rfl

theorem reflected_counting (L : ℝ) (events : List LCFSTimedReversal.Event) :
    FiniteCounting.counting (observedArrivals (events.reverse.map (LCFSTimedReversal.reflect L))) =
      (FiniteCounting.counting (observedDepartures events)).map (fun t => L - t) := by
  rw [reflected_arrivals, FiniteCounting.counting_map _ _ (show Measurable (fun t : ℝ => L - t) from measurable_const.sub measurable_id),
    LCFSChildRelabel.counting_perm (List.reverse_perm _)]

/-- A completed regular suffix of the actual queue is reconstructed
exactly from its departure point measure and elapsed time. -/
theorem window_state_of_completed_trace {original : State} {suffix : List LCFSStackReversal.Action}
    (hTrace : LCFSRegularTrace.REvolution original suffix []) (hOriginal : LCFSRegularTrace.Interior original)
    (μ : Measure ℝ)
    (hDepartures : μ.restrict (Set.Ioc 0 (LCFSStackReversal.elapsed suffix : ℝ)) =
      FiniteCounting.counting (observedDepartures (LCFSTimedReversal.observe 0 suffix))) :
    windowState (LCFSStackReversal.elapsed suffix) μ = original := by
  unfold windowState windowInput
  rw [hDepartures, ← reflected_counting, ← LCFSTimedReversal.observe_reverse]
  have hReverse : LCFSRegularTrace.REvolution [] (LCFSStackReversal.reverseActions suffix)
      (LCFSStackReversal.flip original) := hTrace.reversed
  have hReconstruct := reconstruct_trace hReverse hOriginal.flip
  rw [LCFSTimedReversal.elapsed_reverse] at hReconstruct
  rw [hReconstruct, LCFSStackReversal.flip_involutive]
end ButterflyQueues.LCFSFiniteReconstruction
