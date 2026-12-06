module
public import ButterflyQueues.BypassWiredOrdinaryHistory
public import ButterflyQueues.BypassPositiveSource
public import ButterflyQueues.BypassFiniteStationaryLimits
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassWiredNativeFifoHistory
open Butterfly TailCoupling BypassFiniteStationaryCoupling
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (wire : Fin d → Fin d)
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * p < 1)

def first (hd : 0 < d) : Construction d rate p :=
  next hr hp hp' hLoad (source (BypassPoissonBoundary.layer d hr hp hp'))
    (wire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩)) BypassLayerAccounting.empty

def model : (n : ℕ) → n < d → Construction d rate p
  | 0, hn => first wire hr hp hp' hLoad hn
  | n + 1, hn => next hr hp hp' hLoad (model n (by omega)) (wire ⟨n, by omega⟩) BypassLayerAccounting.empty

theorem model_matches (n : ℕ) (hn : n < d) : Matches (model wire hr hp hp' hLoad n hn) := by
  induction n with
  | zero => exact next_matches hr hp hp' hLoad _ _ _ (source_matches d hr hp hp')
  | succ n ih => exact next_matches hr hp hp' hLoad _ _ _ (ih (by omega))

def pack : (n : ℕ) → (hn : n < d) →
    NestedRoutingLaw.History (BypassPoissonBoundary.Sample d) (Address d) (n + 1) →
      (model wire hr hp hp' hLoad n hn).Noise
  | 0, _, history => history
  | n + 1, hn, history => (pack n (by omega) history.1, history.2)

theorem pack_preserving (n : ℕ) (hn : n < d) :
    MeasurePreserving (pack wire hr hp hp' hLoad n hn)
      (NestedRoutingLaw.law (BypassPoissonBoundary.law d rate p) p (n + 1))
      (model wire hr hp hp' hLoad n hn).noiseLaw := by
  have := BypassPoissonBoundary.law_probability d hr hp hp'
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (ih (by omega)).prod (MeasurePreserving.id _)

theorem reference_length (n : ℕ) (hn : n < d) :
    (model wire hr hp hp' hLoad n hn).reference.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (model wire hr hp hp' hLoad n (by omega)).reference.length + 1 = n + 1 + 1
    rw [ih]

def external (hd : 0 < d) : BypassPoissonBoundary.Sample d → Inputs d :=
  BypassPositiveSource.external hr hp hp' (wire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩))

theorem first_input_eq (hd : 0 < d) (sample : BypassPoissonBoundary.Sample d) (v : Address d) :
    nextInput (source (BypassPoissonBoundary.layer d hr hp hp'))
      (wire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩)) sample v = external wire hr hp hp' hd sample v := by
  funext n
  exact Bilateral.merge_restriction
    ((BypassPoissonBoundary.input d hr hp hp').output sample v false)
    ((BypassPoissonBoundary.input d hr hp hp').output sample
      (flipBit (wire (BypassPoissonBoundary.incomingStage ⟨0, hd⟩)) v) true) 0 n

theorem output_eq (n : ℕ) (hn : n < d)
    (history : NestedRoutingLaw.History (BypassPoissonBoundary.Sample d) (Address d) (n + 1))
    (v : Address d) (port : Bool) :
    (model wire hr hp hp' hLoad n hn).output (pack wire hr hp hp' hLoad n hn history) v port =
      (if port then FifoInitialState.departure
        (fun j => BypassWiredOrdinaryHistory.inputs wire (external wire hr hp hp' (by omega)) n history.1 v
          (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = true) j)) 0
      else fun j => BypassWiredOrdinaryHistory.inputs wire (external wire hr hp hp' (by omega)) n history.1 v
        (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = false) j)) := by
  induction n generalizing v port with
  | zero =>
    cases port <;> change _ = _
    · exact congrArg (fun a => fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = false) j))
        (first_input_eq wire hr hp hp' (by omega) history.1 v)
    · exact congrArg (fun a => FifoInitialState.departure
        (fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = true) j)) 0)
        (first_input_eq wire hr hp hp' (by omega) history.1 v)
  | succ n ih =>
    have hi (w : Address d) : nextInput (model wire hr hp hp' hLoad n (by omega)) (wire ⟨n, by omega⟩)
        (pack wire hr hp hp' hLoad n (by omega) history.1) w =
        BypassWiredOrdinaryHistory.inputs wire (external wire hr hp hp' (by omega)) (n + 1) history.1 w := by
      unfold nextInput
      rw [ih (by omega) history.1 w false, ih (by omega) history.1 (flipBit (wire ⟨n, by omega⟩) w) true]
      simp only [BypassWiredOrdinaryHistory.inputs, dite_eq_left (show n < d by omega), ite_false, ite_true]
      rfl
    cases port
    · exact congrArg (fun a => fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = false) j)) (hi v)
    · exact congrArg (fun a => FifoInitialState.departure
        (fun j => a (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = true) j)) 0) (hi v)

theorem state_eq (n : ℕ) (hn : n < d)
    (history : NestedRoutingLaw.History (BypassPoissonBoundary.Sample d) (Address d) (n + 1))
    (t : ℝ) (s : Fin (n + 1)) (v : Address d) (port : Bool) :
    (model wire hr hp hp' hLoad n hn).state t (pack wire hr hp hp' hLoad n hn history) s.val (v, port) =
      BypassWiredOrdinaryHistory.state wire (external wire hr hp hp' (by omega)) t (n + 1) history s v port := by
  induction n with
  | zero =>
    have hs : s = Fin.last 0 := by apply Fin.ext; omega
    subst s
    simp only [BypassWiredOrdinaryHistory.state, Fin.lastCases_last, dite_eq_left (show 0 < d by omega)]
    cases port
    · rfl
    · change queueWorkload _ 0 t = queueWorkload _ 0 t
      congr 1
      funext k
      exact congrFun (first_input_eq wire hr hp hp' (by omega) history.1 v) _
  | succ n ih =>
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simp only [BypassWiredOrdinaryHistory.state, Fin.lastCases_last,
        dite_eq_left (show n + 1 < d by omega)]
      change (if n + 1 = (model wire hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
      rw [reference_length wire, ite_eq_left rfl]
      cases port
      · rfl
      · change queueWorkload _ 0 t = queueWorkload _ 0 t
        congr 1
        funext k
        simp only [pack]
        unfold nextArrival nextInput
        rw [output_eq wire, output_eq wire]
        simp only [BypassWiredOrdinaryHistory.inputs, dite_eq_left (show n < d by omega), ite_false, ite_true]
        rfl
    · change (if s.val = (model wire hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
      rw [reference_length wire, ite_eq_right (by omega)]
      simpa only [BypassWiredOrdinaryHistory.state, Fin.lastCases_castSucc, pack, Fin.val_castSucc] using
        ih (by omega) history.1 s

def path (M : Construction d rate p) (data : M.Noise)
    (t : ℝ) (s : Fin d) (v : Address d) (port : Bool) : ENNReal := M.state t data s.val (v, port)

theorem measurable_path (M : Construction d rate p) : Measurable (path M) :=
  measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr
    (fun v => measurable_pi_iff.mpr (fun port => M.measurable_state t s.val (v, port)))))

theorem poisson_path_law (k : ℕ) (wire : Fin (k + 1) → Fin (k + 1)) :
    ((model wire (d := k + 1) hr hp hp' hLoad k (by omega)).noiseLaw).map
        (path (model wire hr hp hp' hLoad k (by omega))) =
      ((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)).map (BypassWiredOrdinaryHistory.ordinary wire) := by
  have := BypassPoissonBoundary.law_probability (k + 1) hr hp hp'
  let μ := BypassPoissonBoundary.law (k + 1) rate p
  let M := model wire (d := k + 1) hr hp hp' hLoad k (by omega)
  let packed := pack wire (d := k + 1) hr hp hp' hLoad k (by omega) ∘
    (NestedRoutingCoordinates.flatten (BypassPoissonBoundary.Sample (k + 1)) (Address (k + 1)) (k + 1)).symm
  have hPack : MeasurePreserving packed (μ.prod (RatedButterfly.routingLaw (k + 1) p)) M.noiseLaw :=
    (pack_preserving wire hr hp hp' hLoad k (by omega)).comp
      ((NestedRoutingCoordinates.flatten_preserving μ p (k + 1)).symm
        (NestedRoutingCoordinates.flatten (BypassPoissonBoundary.Sample (k + 1)) (Address (k + 1)) (k + 1)))
  have hExt := (BypassPositiveSource.external_preserving hr hp hp'
    (wire (BypassPoissonBoundary.incomingStage (⟨0, by omega⟩ : Fin (k + 1))))).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (k + 1) p))
  have hEq : path M ∘ packed = BypassWiredOrdinaryHistory.ordinary wire ∘
      Prod.map (external wire hr hp hp' (by omega)) id := by
    funext pair t s v port
    change M.state t (packed pair) s.val (v, port) = _
    dsimp only [M, packed, Function.comp_apply]
    rw [state_eq wire, BypassWiredOrdinaryHistory.history_ordinary wire]
    rfl
  change M.noiseLaw.map (path M) = _
  rw [← hPack.map_eq, Measure.map_map (measurable_path M) hPack.measurable, hEq]
  change Measure.map (BypassWiredOrdinaryHistory.ordinary wire ∘
    Prod.map (BypassPositiveSource.external hr hp hp'
      (wire (BypassPoissonBoundary.incomingStage (⟨0, by omega⟩ : Fin (k + 1))))) id)
      ((BypassPoissonBoundary.law (k + 1) rate p).prod (RatedButterfly.routingLaw (k + 1) p)) = _
  rw [← Measure.map_map (BypassWiredOrdinaryHistory.measurable_ordinary wire) hExt.measurable, hExt.map_eq]

end ButterflyQueues.BypassWiredNativeFifoHistory
