module
public import ButterflyQueues.FirstLevelCoupling
public import ButterflyQueues.AdaptiveQueueStateLaw
public import ButterflyQueues.FifoLayerAccounting
public import ButterflyQueues.NativePoissonFuture
public import ButterflyQueues.LCFSBoundaryStateLaw
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.NativeFifoHistory
open Butterfly TailCoupling FiniteStationaryCoupling
abbrev Sources (d : ℕ) := Address d → BilateralRenewal.Gaps × ℝ
variable {d : ℕ} {rate : NNReal} {p : unitInterval}
variable (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

/-- Native stationary coupling after adding n further FIFO levels. -/
def model : (n : ℕ) → n < d → Construction d rate p
  | 0, _ => first hr hp hp' hLoad FifoLayerAccounting.empty
  | n + 1, hn => next hr hp hp' hLoad (model n (by omega)) ⟨n, by omega⟩ FifoLayerAccounting.empty

theorem model_matches (n : ℕ) (hn : n < d) : Matches (model hr hp hp' hLoad n hn) := by
  induction n with
  | zero => exact first_matches hr hp hp' hLoad _
  | succ n ih => exact next_matches hr hp hp' hLoad _ _ _ (ih (by omega))

def pack : (n : ℕ) → (hn : n < d) →
    NestedRoutingLaw.History (Sources d) (Address d) (n + 1) → (model hr hp hp' hLoad n hn).Noise
  | 0, _, history => history
  | n + 1, hn, history => (pack n (by omega) history.1, history.2)

theorem pack_preserving (n : ℕ) (hn : n < d) :
    MeasurePreserving (pack hr hp hp' hLoad n hn)
      (NestedRoutingLaw.law
        (Measure.infinitePi (fun _ : Address d => PoissonOriginCalibration.samplingLaw rate)) p (n + 1))
      (model hr hp hp' hLoad n hn).noiseLaw := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (ih (by omega)).prod (MeasurePreserving.id _)

theorem reference_length (n : ℕ) (hn : n < d) :
    (model hr hp hp' hLoad n hn).reference.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (model hr hp hp' hLoad n (by omega)).reference.length + 1 = n + 1 + 1
    rw [ih]

theorem output_eq (n : ℕ) (hn : n < d)
    (history : NestedRoutingLaw.History (Sources d) (Address d) (n + 1)) (v : Address d) (port : Bool) :
    (model hr hp hp' hLoad n hn).output (pack hr hp hp' hLoad n hn history) v port =
      TailCoupling.output InitialQueue.empty (fun j =>
        AdaptiveNetworkRouting.singleInputs (fun _ => FifoLayerAccounting.empty)
          StationaryCouplingBase.external n history.1 v
            (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = port) j)) := by
  induction n generalizing v port with
  | zero => rfl
  | succ n ih =>
    change TailCoupling.output InitialQueue.empty (fun j =>
      mergeArrivals
        ((model hr hp hp' hLoad n (by omega)).output
          (pack hr hp hp' hLoad n (by omega) history.1) v false)
        ((model hr hp hp' hLoad n (by omega)).output
          (pack hr hp hp' hLoad n (by omega) history.1) (flipBit ⟨n, by omega⟩ v) true)
        (Nat.nth (fun k : ℕ => history.2 v (k : ℤ) = port) j)) = _
    rw [ih, ih]
    simp only [AdaptiveNetworkRouting.singleInputs, dite_eq_left (show n < d by omega),
      AdaptiveNetworkRouting.singleStep]
    rfl
theorem state_eq (n : ℕ) (hn : n < d)
    (history : NestedRoutingLaw.History (Sources d) (Address d) (n + 1))
    (t : ℝ) (s : Fin (n + 1)) (v : Address d) (port : Bool) :
    (model hr hp hp' hLoad n hn).state t (pack hr hp hp' hLoad n hn history) s.val (v, port) =
      AdaptiveQueueStateLaw.state (fun _ => FifoLayerAccounting.empty) (fun _ => FifoLayerAccounting.empty)
        (fun data : Sources d => (StationaryCouplingBase.external data, StationaryCouplingBase.external data))
        false t (n + 1) history s v port := by
  induction n with
  | zero =>
    have hs : s = Fin.last 0 := by apply Fin.ext; omega
    subst s
    simp only [AdaptiveQueueStateLaw.state, Fin.lastCases_last,
      dite_eq_left (show 0 < d by omega), Bool.false_eq_true, ite_false]
    rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simp only [AdaptiveQueueStateLaw.state, Fin.lastCases_last,
        dite_eq_left (show n + 1 < d by omega), Bool.false_eq_true, ite_false]
      change (if n + 1 = (model hr hp hp' hLoad n (by omega)).reference.length then
        queueWorkload
          (nextArrival (model hr hp hp' hLoad n (by omega)) ⟨n, by omega⟩
            (pack hr hp hp' hLoad n (by omega) history.1, history.2) v port) 0 t else _) = _
      rw [reference_length, ite_eq_left rfl]
      unfold nextArrival nextInput
      rw [output_eq, output_eq]
      rw [← FlatNetworkRouting.left_inputs_eq]
      simp only [AdaptiveNetworkRouting.singleInputs,
        dite_eq_left (show n < d by omega), AdaptiveNetworkRouting.singleStep]
      rfl
    · change (if s.val = (model hr hp hp' hLoad n (by omega)).reference.length then _ else _) = _
      rw [reference_length, ite_eq_right (by omega)]
      simpa only [AdaptiveQueueStateLaw.state, Fin.lastCases_castSucc, pack, Fin.val_castSucc] using
        ih (by omega) history.1 s
def path (M : Construction d rate p) (data : M.Noise)
    (t : ℝ) (s : Fin d) (v : Address d) (port : Bool) : ENNReal := M.state t data s.val (v, port)

theorem measurable_path (M : Construction d rate p) : Measurable (path M) :=
  measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun s => measurable_pi_iff.mpr
    (fun v => measurable_pi_iff.mpr (fun port => M.measurable_state t s.val (v, port)))))

/-- The native stationary coupling's finite FIFO path has exactly the
ordinary Poisson-source/iid-routing law used in the LCFS comparison. -/
theorem poisson_path_law (k : ℕ) :
    ((model (d := k + 1) hr hp hp' hLoad k (by omega)).noiseLaw).map
        (path (model hr hp hp' hLoad k (by omega))) =
      ((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)).map
          (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty)) := by
  have := PoissonOriginCalibration.samplingLaw_probability hr
  let μ := Measure.infinitePi (fun _ : Address (k + 1) => PoissonOriginCalibration.samplingLaw rate)
  let M := model (d := k + 1) hr hp hp' hLoad k (by omega)
  let packed := pack (d := k + 1) hr hp hp' hLoad k (by omega) ∘
    (NestedRoutingCoordinates.flatten (Sources (k + 1)) (Address (k + 1)) (k + 1)).symm
  have hPack : MeasurePreserving packed (μ.prod (RatedButterfly.routingLaw (k + 1) p)) M.noiseLaw :=
    (pack_preserving hr hp hp' hLoad k (by omega)).comp
      ((NestedRoutingCoordinates.flatten_preserving μ p (k + 1)).symm
        (NestedRoutingCoordinates.flatten (Sources (k + 1)) (Address (k + 1)) (k + 1)))
  have hExt := (NativePoissonFuture.external_preserving (k + 1) hr).prod
    (MeasurePreserving.id (RatedButterfly.routingLaw (k + 1) p))
  have hEq : path M ∘ packed =
      LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty) ∘
        Prod.map (@StationaryCouplingBase.external (k + 1)) id := by
    funext pair t s v port
    change M.state t (packed pair) s.val (v, port) = _
    dsimp only [M, packed, Function.comp_apply]
    rw [state_eq]
    rw [AdaptiveQueueStateLaw.history_trajectory]
    rfl
  change M.noiseLaw.map (path M) = _
  rw [← hPack.map_eq, Measure.map_map (measurable_path M) hPack.measurable, hEq,
    ← Measure.map_map (LCFSBoundaryStateLaw.measurable_ordinary _) hExt.measurable, hExt.map_eq]
end ButterflyQueues.NativeFifoHistory
