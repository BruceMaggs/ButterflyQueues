module
public import ButterflyQueues.BypassWiredPrefixAccounting
public import ButterflyQueues.FifoPopulationMeasurability
public import ButterflyQueues.FlatNetworkRouting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassWiredOrdinaryHistory
open Butterfly TailCoupling NestedRoutingLaw
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}

theorem measurable_incoming (stage : Fin d) : Measurable
    (fun pair : Inputs d × TailCoupling.Marks d => BypassLayerAccounting.incoming stage pair.1 pair.2) := by
  have hs (v : Address d) (port : Bool) (n : ℕ) : Measurable
      (fun pair : Inputs d × TailCoupling.Marks d => BypassLayerAccounting.routed pair.1 pair.2 v port n) :=
    measurable_select _ _
      (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst))
      (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) port n
  exact measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
    measurable_merge _ _ (hs v false)
      (FifoInitialState.measurable_departure _ (fun _ => 0) (hs (flipBit stage v) true) measurable_const) n))

theorem measurable_arrivals (wire : Fin d → Fin d) (n : ℕ) (hn : n ≤ d) : Measurable
    (fun pair : Inputs d × (Fin d → TailCoupling.Marks d) => BypassWiredPrefixAccounting.arrivals wire pair.1 pair.2 n hn) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact (measurable_incoming (wire ⟨n, by omega⟩)).comp ((ih (by omega)).prodMk
      ((measurable_pi_apply (⟨n, by omega⟩ : Fin d)).comp measurable_snd))

theorem measurable_population (t : ℝ) : Measurable
    (fun pair : Inputs d × TailCoupling.Marks d => BypassLayerAccounting.population pair.1 pair.2 t) := by
  apply Finset.measurable_sum
  intro v _
  apply FifoPopulationMeasurability.queue
  intro n
  exact measurable_select _ _
    (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp measurable_fst))
    (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp measurable_snd)) true n

theorem measurable_prefix (wire : Fin d → Fin d) (t : ℝ) (n : ℕ) (hn : n ≤ d) : Measurable
    (fun pair : Inputs d × (Fin d → TailCoupling.Marks d) => BypassWiredPrefixAccounting.prefixPopulation wire pair.1 pair.2 t n hn) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih (by omega)).add ((measurable_population t).comp
      ((measurable_arrivals wire n (by omega)).prodMk
        ((measurable_pi_apply (⟨n, by omega⟩ : Fin d)).comp measurable_snd)))

def inputs (wire : Fin d → Fin d) (external : Ω → Inputs d) : (n : ℕ) → History Ω (Address d) n → Inputs d
  | 0, source => external source
  | n + 1, pair => if hn : n < d then
      BypassLayerAccounting.incoming (wire ⟨n, hn⟩) (inputs wire external n pair.1) pair.2
    else inputs wire external n pair.1

theorem measurable_inputs (wire : Fin d → Fin d) (external : Ω → Inputs d) (hm : Measurable external) (n : ℕ) :
    Measurable (inputs wire external n) := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    change Measurable (fun pair : History Ω (Address d) n × NestedRoutingLaw.Marks (Address d) =>
      if hn : n < d then BypassLayerAccounting.incoming (wire ⟨n, hn⟩) (inputs wire external n pair.1) pair.2
      else inputs wire external n pair.1)
    by_cases hn : n < d
    · simp only [inputs, dite_eq_left hn]
      exact (measurable_incoming (wire ⟨n, hn⟩)).comp ((ih.comp measurable_fst).prodMk measurable_snd)
    · simpa only [inputs, dite_eq_right hn, Function.comp_def] using ih.comp measurable_fst

theorem inputs_fromArray (wire : Fin d → Fin d) (external : Ω → Inputs d) (source : Ω) (marks : Fin d → TailCoupling.Marks d)
    (n : ℕ) (hn : n ≤ d) :
    inputs wire external n (FlatNetworkRouting.fromArray source marks n hn) =
      BypassWiredPrefixAccounting.arrivals wire (external source) marks n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if h : n < d then _ else _) = _
    simp only [FlatNetworkRouting.fromArray] 
    rw [dite_eq_left (show n < d by omega), ih]
    rfl

def ordinary (wire : Fin d → Fin d) (pair : Inputs d × (Fin d → TailCoupling.Marks d))
    (t : ℝ) (s : Fin d) (v : Address d) (port : Bool) : ENNReal :=
  if port then queueWorkload (BypassLayerAccounting.routed
    (BypassWiredPrefixAccounting.arrivals wire pair.1 pair.2 s.val s.isLt.le) (pair.2 s) v true) 0 t
  else 0

theorem measurable_ordinary (wire : Fin d → Fin d) : Measurable (@ordinary d wire) := by
  apply measurable_pi_iff.mpr
  intro t
  apply measurable_pi_iff.mpr
  intro s
  apply measurable_pi_iff.mpr
  intro v
  apply measurable_pi_iff.mpr
  intro port
  cases port
  · exact measurable_const
  · apply measurable_queueWorkload _ (fun _ => 0) t _ measurable_const
    intro n
    exact measurable_select _ _
      (fun j => (measurable_pi_apply j).comp ((measurable_pi_apply v).comp
        (measurable_arrivals wire s.val s.isLt.le)))
      (fun j => (measurable_pi_apply (j : ℤ)).comp ((measurable_pi_apply v).comp
        ((measurable_pi_apply s).comp measurable_snd))) true n

def state (wire : Fin d → Fin d) (external : Ω → Inputs d) (t : ℝ) :
    (n : ℕ) → History Ω (Address d) n → Fin n → Address d → Bool → ENNReal
  | 0, _, s => Fin.elim0 s
  | n + 1, history, s => Fin.lastCases
      (fun v port => if hn : n < d then if port then
        queueWorkload (fun k => inputs wire external n history.1 v
          (Nat.nth (fun j : ℕ => history.2 v (j : ℤ) = true) k)) 0 t
        else 0 else 0)
      (state wire external t n history.1) s

theorem state_fromArray (wire : Fin d → Fin d) (external : Ω → Inputs d) (t : ℝ) (source : Ω)
    (marks : Fin d → TailCoupling.Marks d) (n : ℕ) (hn : n ≤ d)
    (s : Fin n) (v : Address d) (port : Bool) :
    state wire external t n (FlatNetworkRouting.fromArray source marks n hn) s v port =
      ordinary wire (external source, marks) t ⟨s.val, by omega⟩ v port := by
  induction n with
  | zero => exact Fin.elim0 s
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) s
    · simp only [state, FlatNetworkRouting.fromArray, Fin.lastCases_last, dite_eq_left (show n < d by omega)]
      rw [inputs_fromArray wire]
      rfl
    · simpa only [state, Fin.lastCases_castSucc, FlatNetworkRouting.fromArray, Fin.val_castSucc] using
        ih (by omega) j

theorem history_ordinary (wire : Fin d → Fin d) (external : Ω → Inputs d)
    (pair : Ω × (Fin d → TailCoupling.Marks d)) (t : ℝ) :
    state wire external t d ((NestedRoutingCoordinates.flatten Ω (Address d) d).symm pair) =
      ordinary wire (external pair.1, pair.2) t := by
  rw [← FlatNetworkRouting.fromArray_full]
  funext s v port
  exact state_fromArray wire external t pair.1 pair.2 d le_rfl s v port

end ButterflyQueues.BypassWiredOrdinaryHistory
