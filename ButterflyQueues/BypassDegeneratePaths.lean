module
public import ButterflyQueues.HypercubeFifoSimulation
import all ButterflyQueues.Routing
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.BypassDegeneratePaths
open Butterfly

theorem routed_absent {T : Type*} [Preorder T] [OrderTop T]
    (marks : ℕ → Bool) (port : Bool) (arrival : ℕ → T)
    (hNone : ∀ n, marks n ≠ port) (n : ℕ) : routedArrivals marks port arrival n = ⊤ := by
  classical
  have hs : Set.ofPred (fun k => marks k = port) = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hNone k
  have hf : (Set.ofPred (fun k => marks k = port)).Finite := hs.symm ▸ Set.finite_empty
  have hc : hf.toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hNone k (hf.mem_toFinset.mp hk)
  have hn : ¬HasPortEvent marks port n := by
    intro h
    have hh := h hf
    rw [hc, Finset.card_empty] at hh
    exact Nat.not_lt_zero n hh
  change (if HasPortEvent marks port n then _ else ⊤) = ⊤
  exact if_neg hn

/-- With deterministic straight routing no packet ever enters a
physical diagonal queue, at any source rate. -/
theorem all_straight_edge_zero {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hMarks : ∀ s v n, marks s v n = false) (edge : Hypercube.Edge d) (t : ℝ) :
    HypercubeFifoSimulation.edgePopulation marks external edge t = 0 := by
  have hA (n : ℕ) : BypassFifoNetwork.queueArrivals marks external (edge.2, edge.1, true) n = ⊤ := by
    exact routed_absent _ true _ (fun k => by rw [hMarks]; decide) n
  have he : BypassFifoNetwork.present marks external (edge.2, edge.1, true) t = ∅ := by
    ext n
    change (_ ≤ (t : ArrivalTime) ∧ _) ↔ False
    rw [hA]
    simp
  change ((BypassFifoNetwork.present marks external (edge.2, edge.1, true) t).encard : ENNReal) = 0
  simp [he]

theorem all_straight_node_zero {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hMarks : ∀ s v n, marks s v n = false) (node : Hypercube.Node d) (t : ℝ) :
    HypercubeFifoSimulation.nodePopulation marks external node t = 0 := by
  simp only [HypercubeFifoSimulation.nodePopulation, all_straight_edge_zero marks external hMarks,
    Finset.sum_const_zero]

theorem switch_top (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime)
    (hA : ∀ n, arrival n = ⊤) (port : Bool) (n : ℕ) :
    BypassFifoNetwork.switch marks arrival port n = ⊤ := by
  have hr (k : ℕ) : routedArrivals marks port arrival k = ⊤ :=
    top_unique (le_routedArrivals marks port arrival ⊤ (fun j => by rw [hA]) k)
  unfold BypassFifoNetwork.switch
  cases n <;> simp [FifoServiceTimes.departure, hr]

theorem arrivals_top (d : ℕ) (marks : Routing d) (level : ℕ) (hLevel : level ≤ d)
    (v : Address d) (n : ℕ) :
    BypassFifoNetwork.arrivals d marks (fun _ _ => ⊤) level hLevel v n = ⊤ := by
  induction level generalizing v n with
  | zero => rfl
  | succ level ih =>
    change mergeArrivals _ _ n = ⊤
    have hL := switch_top (marks ⟨level, by omega⟩ v)
      (BypassFifoNetwork.arrivals d marks (fun _ _ => ⊤) level (by omega) v)
      (fun j => ih (by omega) v j) false
    have hR := switch_top (marks ⟨level, by omega⟩ (flipBit ⟨level, by omega⟩ v))
      (BypassFifoNetwork.arrivals d marks (fun _ _ => ⊤) level (by omega) (flipBit ⟨level, by omega⟩ v))
      (fun j => ih (by omega) _ j) true
    have h0 : mergeArrivals
        (BypassFifoNetwork.switch (marks ⟨level, by omega⟩ v)
          (BypassFifoNetwork.arrivals d marks (fun _ _ => ⊤) level (by omega) v) false)
        (BypassFifoNetwork.switch (marks ⟨level, by omega⟩ (flipBit ⟨level, by omega⟩ v))
          (BypassFifoNetwork.arrivals d marks (fun _ _ => ⊤) level (by omega) (flipBit ⟨level, by omega⟩ v)) true) 0 = ⊤ := by
      rw [mergeArrivals_zero, hL 0, hR 0]
      exact min_self _
    apply top_unique
    exact h0.symm.trans_le (mergeArrivals_monotone _ _ (BypassFifoNetwork.switch_monotone _ _ false)
      (BypassFifoNetwork.switch_monotone _ _ true) (Nat.zero_le n))

theorem no_arrivals_edge_zero {d : ℕ} (marks : Routing d) (edge : Hypercube.Edge d) (t : ℝ) :
    HypercubeFifoSimulation.edgePopulation marks (fun _ _ => ⊤) edge t = 0 := by
  have hA (n : ℕ) : BypassFifoNetwork.queueArrivals marks (fun _ _ => ⊤) (edge.2, edge.1, true) n = ⊤ :=
    top_unique (le_routedArrivals _ _ _ ⊤
      (fun j => by rw [arrivals_top]) n)
  have he : BypassFifoNetwork.present marks (fun _ _ => ⊤) (edge.2, edge.1, true) t = ∅ := by
    ext n
    change (_ ≤ (t : ArrivalTime) ∧ _) ↔ False
    rw [hA]
    simp
  change ((BypassFifoNetwork.present marks (fun _ _ => ⊤) (edge.2, edge.1, true) t).encard : ENNReal) = 0
  simp [he]

theorem all_diagonal_switch_eq (marks : ℕ → Bool) (arrival : ℕ → ArrivalTime)
    (hMarks : ∀ n, marks n = true) (port : Bool) :
    BypassFifoNetwork.switch marks arrival port = fifoSwitchDepartures marks arrival port := by
  cases port
  · have hr (n : ℕ) : routedArrivals marks false arrival n = ⊤ :=
      routed_absent marks false arrival (fun k => by rw [hMarks]; decide) n
    funext n
    change FifoServiceTimes.departure 0 (routedArrivals marks false arrival) n =
      fifoDepartureTime (routedArrivals marks false arrival) n
    rw [← FifoServiceTimes.unit_eq]
    cases n <;> simp [FifoServiceTimes.departure, hr]
  · exact BypassFifoNetwork.diagonal_eq marks arrival

/-- At p=1 the zero-service model is exactly the already constructed
unit-service FIFO network: its changed straight ports receive no packets. -/
theorem all_diagonal_arrivals_eq {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hMarks : ∀ s v n, marks s v n = true) (level : ℕ) (hLevel : level ≤ d) :
    BypassFifoNetwork.arrivals d marks external level hLevel = fifoArrivals d marks external level hLevel := by
  induction level with
  | zero => rfl
  | succ level ih =>
    funext v
    simp only [BypassFifoNetwork.arrivals, fifoArrivals]
    rw [ih (by omega), all_diagonal_switch_eq _ _ (hMarks _ _) false,
      all_diagonal_switch_eq _ _ (hMarks _ _) true]

theorem all_diagonal_departures_eq {d : ℕ} (marks : Routing d) (external : ExternalArrivals d)
    (hMarks : ∀ s v n, marks s v n = true) (arc : Arc d) :
    BypassFifoNetwork.departures marks external arc = fifoDepartures marks external arc := by
  unfold BypassFifoNetwork.departures fifoDepartures
  rw [all_diagonal_arrivals_eq marks external hMarks]
  exact all_diagonal_switch_eq _ _ (hMarks _ _) _

end ButterflyQueues.BypassDegeneratePaths
