module
public import ButterflyQueues.BypassOrdinaryHistory
public import ButterflyQueues.BypassPositiveSource
public import ButterflyQueues.BypassFiniteStationaryLimits
public import ButterflyQueues.BypassPoissonFifoLimits
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassDrivenFifoHistory
open Butterfly TailCoupling BypassFiniteStationaryCoupling
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (boundary : Construction d rate p)
variable (hLength : boundary.reference.length = 0) (hMatching : Matches boundary)
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * p < 1)

def first (hd : 0 < d) : Construction d rate p :=
  next hr hp hp' hLoad boundary
    (BypassPoissonBoundary.incomingStage ⟨0, hd⟩) BypassLayerAccounting.empty

def model : (n : ℕ) → n < d → Construction d rate p
  | 0, hn => first boundary hr hp hp' hLoad hn
  | n + 1, hn => next hr hp hp' hLoad (model n (by omega)) ⟨n, by omega⟩ BypassLayerAccounting.empty

include hMatching in
theorem model_matches (n : ℕ) (hn : n < d) : Matches (model boundary hr hp hp' hLoad n hn) := by
  induction n with
  | zero => exact next_matches hr hp hp' hLoad _ _ _ hMatching
  | succ n ih => exact next_matches hr hp hp' hLoad _ _ _ (ih (by omega))

def pack : (n : ℕ) → (hn : n < d) →
    NestedRoutingLaw.History (boundary.Noise) (Address d) (n + 1) →
      (model boundary hr hp hp' hLoad n hn).Noise
  | 0, _, history => history
  | n + 1, hn, history => (pack n (by omega) history.1, history.2)

theorem pack_preserving (n : ℕ) (hn : n < d) :
    MeasurePreserving (pack boundary hr hp hp' hLoad n hn)
      (NestedRoutingLaw.law boundary.noiseLaw p (n + 1))
      (model boundary hr hp hp' hLoad n hn).noiseLaw := by
  have := boundary.noise_probability
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (ih (by omega)).prod (MeasurePreserving.id _)

include hLength in
theorem reference_length (n : ℕ) (hn : n < d) :
    (model boundary hr hp hp' hLoad n hn).reference.length = n + 1 := by
  induction n with
  | zero =>
    change boundary.reference.length + 1 = 0 + 1
    rw [hLength]
  | succ n ih =>
    change (model boundary hr hp hp' hLoad n (by omega)).reference.length + 1 = n + 1 + 1
    rw [ih]

def external (hd : 0 < d) : boundary.Noise → Inputs d :=
  nextInput boundary (BypassPoissonBoundary.incomingStage ⟨0, hd⟩)

theorem first_input_eq (hd : 0 < d) (sample : boundary.Noise) (v : Address d) :
    nextInput boundary (BypassPoissonBoundary.incomingStage ⟨0, hd⟩) sample v = external boundary hd sample v := rfl

theorem output_eq (n : ℕ) (hn : n < d)
    (history : NestedRoutingLaw.History (boundary.Noise) (Address d) (n + 1))
    (v : Address d) (port : Bool) :
    (model boundary hr hp hp' hLoad n hn).output (pack boundary hr hp hp' hLoad n hn history) v port =
      (if port then FifoInitialState.departure
        (fun j => BypassOrdinaryHistory.inputs (external boundary (by omega)) n history.1 v
          (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = true) j)) 0
      else fun j => BypassOrdinaryHistory.inputs (external boundary (by omega)) n history.1 v
        (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = false) j)) := by
  induction n generalizing v port with
  | zero =>
    cases port <;> change _ = _
    · exact congrArg (fun a => fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = false) j))
        (first_input_eq boundary (by omega) history.1 v)
    · exact congrArg (fun a => FifoInitialState.departure
        (fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = true) j)) 0)
        (first_input_eq boundary (by omega) history.1 v)
  | succ n ih =>
    have hi (w : Address d) : nextInput (model boundary hr hp hp' hLoad n (by omega)) ⟨n, by omega⟩
        (pack boundary hr hp hp' hLoad n (by omega) history.1) w =
        BypassOrdinaryHistory.inputs (external boundary (by omega)) (n + 1) history.1 w := by
      unfold nextInput
      rw [ih (by omega) history.1 w false, ih (by omega) history.1 (flipBit ⟨n, by omega⟩ w) true]
      simp only [BypassOrdinaryHistory.inputs, dite_eq_left (show n < d by omega), ite_false, ite_true]
      rfl
    cases port
    · exact congrArg (fun a => fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = false) j)) (hi v)
    · exact congrArg (fun a => FifoInitialState.departure
        (fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = true) j)) 0) (hi v)

include hLength in
theorem state_eq (n : ℕ) (hn : n < d)
    (history : NestedRoutingLaw.History (boundary.Noise) (Address d) (n + 1))
    (t : ℝ) (s : Fin (n + 1)) (v : Address d) (port : Bool) :
    (model boundary hr hp hp' hLoad n hn).state t (pack boundary hr hp hp' hLoad n hn history) s.val (v, port) =
      BypassOrdinaryHistory.state (external boundary (by omega)) t (n + 1) history s v port := by
  induction n with
  | zero =>
    have hs : s = Fin.last 0 := by apply Fin.ext; omega
    subst s
    simp only [BypassOrdinaryHistory.state, Fin.lastCases_last, dite_eq_left (show 0 < d by omega)]
    change (if 0 = boundary.reference.length then _ else _) = _
    rw [hLength, ite_eq_left rfl]
    cases port
    · rfl
    · rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simp only [BypassOrdinaryHistory.state, Fin.lastCases_last,
        dite_eq_left (show n + 1 < d by omega)]
      change (if n + 1 = (model boundary hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
      rw [reference_length boundary hLength, ite_eq_left rfl]
      cases port
      · rfl
      · change queueWorkload _ 0 t = queueWorkload _ 0 t
        congr 1
        funext k
        simp only [pack]
        unfold nextArrival nextInput
        rw [output_eq, output_eq]
        simp only [BypassOrdinaryHistory.inputs, dite_eq_left (show n < d by omega), ite_false, ite_true]
        rfl
    · change (if s.val = (model boundary hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
      rw [reference_length boundary hLength, ite_eq_right (by omega)]
      simpa only [BypassOrdinaryHistory.state, Fin.lastCases_castSucc, pack, Fin.val_castSucc] using
        ih (by omega) history.1 s

def path (M : Construction d rate p) (data : M.Noise)
    (t : ℝ) (s : Fin d) (v : Address d) (port : Bool) : ENNReal := M.state t data s.val (v, port)

theorem measurable_path (M : Construction d rate p) : Measurable (path M) :=
  measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr
    (fun v => measurable_pi_iff.mpr (fun port => M.measurable_state t s.val (v, port)))))


theorem reference_eq (hReference : boundary.reference =
    BypassJointStationaryNetwork.source (BypassPoissonBoundary.layer d hr hp hp'))
    (n : ℕ) (hn : n < d) :
    (model boundary hr hp hp' hLoad n hn).reference =
      (BypassNativeFifoHistory.model hr hp hp' hLoad n hn).reference := by
  induction n with
  | zero => exact congrArg (fun old => BypassJointStationaryNetwork.next hr hp hp' hLoad old
      (BypassPoissonBoundary.incomingStage ⟨0, hn⟩)) hReference
  | succ n ih => exact congrArg (fun old => BypassJointStationaryNetwork.next hr hp hp' hLoad old
      ⟨n, by omega⟩) (ih (by omega))

theorem finite_path_law (k : ℕ) (boundary : Construction (k + 1) rate p)
    (hEmpty : boundary.reference.length = 0) :
    ((model boundary hr hp hp' hLoad k (by omega)).noiseLaw).map
      (path (model boundary hr hp hp' hLoad k (by omega))) =
    (boundary.noiseLaw.prod (RatedButterfly.routingLaw (k + 1) p)).map
      (BypassOrdinaryHistory.ordinary ∘ Prod.map (external boundary (by omega)) id) := by
  let M := model boundary hr hp hp' hLoad k (by omega)
  let packed := pack boundary hr hp hp' hLoad k (by omega) ∘
    (NestedRoutingCoordinates.flatten boundary.Noise (Address (k + 1)) (k + 1)).symm
  have hPack : MeasurePreserving packed
      (boundary.noiseLaw.prod (RatedButterfly.routingLaw (k + 1) p)) M.noiseLaw :=
    (pack_preserving boundary hr hp hp' hLoad k (by omega)).comp
      ((NestedRoutingCoordinates.flatten_preserving boundary.noiseLaw p (k + 1)).symm
        (NestedRoutingCoordinates.flatten boundary.Noise (Address (k + 1)) (k + 1)))
  have hEq : path M ∘ packed = BypassOrdinaryHistory.ordinary ∘
      Prod.map (external boundary (by omega)) id := by
    funext pair t s v port
    change M.state t (packed pair) s.val (v, port) = _
    dsimp only [M, packed, Function.comp_apply]
    rw [state_eq boundary hEmpty, BypassOrdinaryHistory.history_ordinary]
    rfl
  change M.noiseLaw.map (path M) = _
  rw [← hPack.map_eq, Measure.map_map (measurable_path M) hPack.measurable, hEq]

/-- The ordinary FIFO tail driven by this very boundary source has the
stationary bounded-observation limit. The boundary may be a PS departure
process; it is not resampled as a new Poisson source. -/
theorem observation_limit (k : ℕ) (boundary : Construction (k + 1) rate p)
    (hEmpty : boundary.reference.length = 0) (hMatching : Matches boundary)
    (φ : BypassPoissonFifoLimits.Cube (k + 1) → ℝ) (hφ : Measurable φ) (K : ℝ)
    (hBound : ∀ x, ‖φ x‖ ≤ K) :
    Tendsto (fun n : ℕ => ∫ pair,
      φ (BypassOrdinaryHistory.ordinary (external boundary (by omega) pair.1, pair.2) (n : ℝ))
      ∂boundary.noiseLaw.prod (RatedButterfly.routingLaw (k + 1) p)) atTop
      (𝓝 (∫ sample, φ (BypassPoissonFifoLimits.view
        ((model boundary hr hp hp' hLoad k (by omega)).reference.state 0 sample))
        ∂(model boundary hr hp hp' hLoad k (by omega)).reference.base.measure)) := by
  let M := model boundary hr hp hp' hLoad k (by omega)
  have hExt : Measurable (external boundary (by omega : 0 < k + 1)) :=
    measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
      measurable_nextInput boundary (BypassPoissonBoundary.incomingStage ⟨0, by omega⟩) v n))
  have hIdent : IdentDistrib (path M)
      (BypassOrdinaryHistory.ordinary ∘ Prod.map (external boundary (by omega)) id)
      M.noiseLaw (boundary.noiseLaw.prod (RatedButterfly.routingLaw (k + 1) p)) :=
    ⟨(measurable_path M).aemeasurable,
      (BypassOrdinaryHistory.measurable_ordinary.comp (hExt.prodMap measurable_id)).aemeasurable,
      finite_path_law (hr := hr) (hp := hp) (hp' := hp') (hLoad := hLoad)
        (k := k) (boundary := boundary) boundary hEmpty⟩
  have hLim := BypassFiniteStationaryCoupling.observation_limit M
    (model_matches boundary hMatching hr hp hp' hLoad k (by omega))
    (φ ∘ BypassPoissonFifoLimits.view) (hφ.comp BypassPoissonFifoLimits.measurable_view)
    K (fun history => hBound _)
  apply hLim.congr'
  apply Eventually.of_forall
  intro n
  have hi := (hIdent.comp (hφ.comp (measurable_pi_apply (n : ℝ)))).integral_eq
  exact hi

end ButterflyQueues.BypassDrivenFifoHistory
