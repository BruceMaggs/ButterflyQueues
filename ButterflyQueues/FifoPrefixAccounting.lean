module
public import ButterflyQueues.FifoLayerAccounting
public import ButterflyQueues.FlatNetworkRouting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.FifoPrefixAccounting
open Butterfly TailCoupling FifoLayerAccounting
variable {d : ℕ}

def arrivals (external : Inputs d) (marks : Fin d → Marks d) (n : ℕ) (hn : n ≤ d) : Inputs d :=
  (TailCoupling.network d (fun _ => FifoLayerAccounting.empty) (fun _ => FifoLayerAccounting.empty)
    marks (external, external) n hn).1

theorem arrivals_succ (external : Inputs d) (marks : Fin d → Marks d) (n : ℕ) (hn : n + 1 ≤ d) :
    arrivals external marks (n + 1) hn = incoming ⟨n, by omega⟩
      (arrivals external marks n (by omega)) (marks ⟨n, by omega⟩) := by
  change (step ⟨n, by omega⟩ FifoLayerAccounting.empty FifoLayerAccounting.empty (marks ⟨n, by omega⟩)
    (TailCoupling.network d (fun _ => FifoLayerAccounting.empty) (fun _ => FifoLayerAccounting.empty)
      marks (external, external) n (by omega))).1 = _
  rw [← FlatNetworkRouting.singleStep_left, ← incoming_eq_singleStep]
  rfl

def prefixPopulation (external : Inputs d) (marks : Fin d → Marks d) (t : ℝ) :
    (n : ℕ) → n ≤ d → ENNReal
  | 0, _ => 0
  | n + 1, hn => prefixPopulation external marks t n (by omega) +
      FifoLayerAccounting.population (arrivals external marks n (by omega)) (marks ⟨n, by omega⟩) t

/-- Summing physical queue populations cancels every internal flow:
only the external arrivals and the chosen output cut remain. -/
theorem conservation (external : Inputs d) (marks : Fin d → Marks d)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite) (t : ℝ)
    (n : ℕ) (hn : n ≤ d) :
    prefixPopulation external marks t n hn + inputCount (arrivals external marks n hn) t =
      inputCount external t := by
  induction n with
  | zero => exact zero_add _
  | succ n ih =>
    rw [prefixPopulation, arrivals_succ]
    rw [add_assoc, FifoLayerAccounting.conservation _ _ _ (hInfinite ⟨n, by omega⟩) t]
    exact ih (by omega)

theorem incoming_mono (stage : Fin d) (early late : Inputs d) (marks : Marks d)
    (h : ∀ v n, early v n ≤ late v n) : ∀ v n, incoming stage early marks v n ≤ incoming stage late marks v n := by
  have hD (v : Address d) (port : Bool) (n : ℕ) : departures early marks v port n ≤ departures late marks v port n := by
    unfold departures
    rw [FifoInitialState.empty_eq, FifoInitialState.empty_eq]
    exact fifoDeparture_mono _ _ (fun j => h v _) n
  intro v n
  exact mergeArrivals_mono _ _ _ _ (hD v false) (hD (flipBit stage v) true) n

theorem arrivals_mono (early late : Inputs d) (marks : Fin d → Marks d)
    (h : ∀ v n, early v n ≤ late v n) (n : ℕ) (hn : n ≤ d) :
    ∀ v k, arrivals early marks n hn v k ≤ arrivals late marks n hn v k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [arrivals_succ, arrivals_succ]
    exact incoming_mono _ _ _ _ (ih (by omega))

theorem le_of_balances {first second outFirst outSecond total : ENNReal}
    (hFirst : first + outFirst = total) (hSecond : second + outSecond = total)
    (hFinite : total ≠ ⊤) (hOutputs : outSecond ≤ outFirst) : first ≤ second := by
  have hLe : outFirst ≤ total := by rw [← hFirst]; exact le_add_of_nonneg_left (by exact zero_le)
  have hNotTop := ne_top_of_le_ne_top hFinite hLe
  apply ENNReal.le_of_add_le_add_right hNotTop
  rw [hFirst, ← hSecond]
  exact add_le_add le_rfl hOutputs

/-- An earlier first-level output boundary gives a smaller total
prefix population once each first-level queue's own conservation law
is included. This does not assert per-queue pathwise population order. -/
theorem prefix_conversion (early late : Inputs d) (marks : Fin d → Marks d)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (hOrder : ∀ v k, early v k ≤ late v k) (t : ℝ) (n : ℕ) (hn : n ≤ d)
    (firstEarly firstLate total : ENNReal)
    (hEarly : firstEarly + inputCount early t = total)
    (hLate : firstLate + inputCount late t = total) (hFinite : total ≠ ⊤) :
    firstEarly + prefixPopulation early marks t n hn ≤ firstLate + prefixPopulation late marks t n hn := by
  have hBalanceE : (firstEarly + prefixPopulation early marks t n hn) +
      inputCount (arrivals early marks n hn) t = total := by
    rw [add_assoc, conservation early marks hInfinite t n hn]
    exact hEarly
  have hBalanceL : (firstLate + prefixPopulation late marks t n hn) +
      inputCount (arrivals late marks n hn) t = total := by
    rw [add_assoc, conservation late marks hInfinite t n hn]
    exact hLate
  apply le_of_balances hBalanceE hBalanceL hFinite
  unfold inputCount
  apply Finset.sum_le_sum
  intro v hv
  exact PacketCountAccounting.counts_antitone (arrivals_mono early late marks hOrder n hn v) t
end ButterflyQueues.FifoPrefixAccounting
