module
public import ButterflyQueues.BypassLayerAccounting
public import ButterflyQueues.PacketCountAccounting
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.BypassWiredPrefixAccounting
open Butterfly TailCoupling BypassLayerAccounting
variable {d : ℕ}

def arrivals (wire : Fin d → Fin d) (external : Inputs d) (marks : Fin d → Marks d) :
    (n : ℕ) → n ≤ d → Inputs d
  | 0, _ => external
  | n + 1, hn => incoming (wire ⟨n, by omega⟩) (arrivals wire external marks n (by omega)) (marks ⟨n, by omega⟩)

@[simp] theorem arrivals_succ (wire : Fin d → Fin d) (external : Inputs d) (marks : Fin d → Marks d) (n : ℕ) (hn : n + 1 ≤ d) :
    arrivals wire external marks (n + 1) hn = incoming (wire ⟨n, by omega⟩)
      (arrivals wire external marks n (by omega)) (marks ⟨n, by omega⟩) := rfl

def prefixPopulation (wire : Fin d → Fin d) (external : Inputs d) (marks : Fin d → Marks d) (t : ℝ) :
    (n : ℕ) → n ≤ d → ENNReal
  | 0, _ => 0
  | n + 1, hn => prefixPopulation wire external marks t n (by omega) +
      BypassLayerAccounting.population (arrivals wire external marks n (by omega)) (marks ⟨n, by omega⟩) t

theorem arrivals_regular (wire : Fin d → Fin d) (external : Inputs d) (marks : Fin d → Marks d) (hReg : Regular external)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (n : ℕ) (hn : n ≤ d) : Regular (arrivals wire external marks n hn) := by
  induction n with
  | zero => exact hReg
  | succ n ih =>
    rw [arrivals_succ wire]
    exact incoming_regular _ _ _ (ih (by omega)) (hInfinite _)

theorem conservation (wire : Fin d → Fin d) (external : Inputs d) (marks : Fin d → Marks d) (hReg : Regular external)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite) (t : ℝ)
    (n : ℕ) (hn : n ≤ d) :
    prefixPopulation wire external marks t n hn + inputCount (arrivals wire external marks n hn) t = inputCount external t := by
  induction n with
  | zero => exact zero_add _
  | succ n ih =>
    rw [prefixPopulation, arrivals_succ wire, add_assoc,
      BypassLayerAccounting.conservation _ _ _ (arrivals_regular wire external marks hReg hInfinite n (by omega))
        (hInfinite ⟨n, by omega⟩) t]
    exact ih (by omega)

theorem incoming_mono (stage : Fin d) (early late : Inputs d) (marks : Marks d)
    (h : ∀ v n, early v n ≤ late v n) :
    ∀ v n, incoming stage early marks v n ≤ incoming stage late marks v n := by
  have hD (v : Address d) (port : Bool) (n : ℕ) :
      departures early marks v port n ≤ departures late marks v port n := by
    cases port
    · exact h v _
    · change FifoInitialState.departure _ 0 n ≤ FifoInitialState.departure _ 0 n
      rw [FifoInitialState.empty_eq, FifoInitialState.empty_eq]
      exact fifoDeparture_mono _ _ (fun j => h v _) n
  intro v n
  exact mergeArrivals_mono _ _ _ _ (hD v false) (hD (flipBit stage v) true) n

theorem arrivals_mono (wire : Fin d → Fin d) (early late : Inputs d) (marks : Fin d → Marks d)
    (h : ∀ v n, early v n ≤ late v n) (n : ℕ) (hn : n ≤ d) :
    ∀ v k, arrivals wire early marks n hn v k ≤ arrivals wire late marks n hn v k := by
  induction n with
  | zero => exact h
  | succ n ih => exact incoming_mono _ _ _ _ (ih (by omega))

/-- The stationary auxiliary's initial jobs require an upper conservation wire
bound. Instantaneous straight service contributes no population term. -/
theorem prefix_conversion_upper (wire : Fin d → Fin d) (early late : Inputs d) (marks : Fin d → Marks d)
    (hRegE : Regular early) (hRegL : Regular late)
    (hInfinite : ∀ s v port, {n : ℕ | marks s v (n : ℤ) = port}.Infinite)
    (hOrder : ∀ v k, early v k ≤ late v k) (time : ℝ) (n : ℕ) (hn : n ≤ d)
    (firstEarly firstLate total : ENNReal)
    (hEarly : firstEarly + inputCount early time = total)
    (hLate : total ≤ firstLate + inputCount late time) (hFinite : total ≠ ⊤) :
    firstEarly + prefixPopulation wire early marks time n hn ≤
      firstLate + prefixPopulation wire late marks time n hn := by
  have hBalance : (firstEarly + prefixPopulation wire early marks time n hn) +
      inputCount (arrivals wire early marks n hn) time = total := by
    rw [add_assoc, conservation wire early marks hRegE hInfinite time n hn]
    exact hEarly
  have hOut : inputCount (arrivals wire late marks n hn) time ≤ inputCount (arrivals wire early marks n hn) time := by
    apply Finset.sum_le_sum
    intro v hv
    exact PacketCountAccounting.counts_antitone (arrivals_mono wire early late marks hOrder n hn v) time
  have hNotTop : inputCount (arrivals wire early marks n hn) time ≠ ⊤ :=
    ne_top_of_le_ne_top hFinite (by rw [← hBalance]; exact le_add_of_nonneg_left bot_le)
  apply ENNReal.le_of_add_le_add_right hNotTop
  rw [hBalance]
  calc
    total ≤ firstLate + inputCount late time := hLate
    _ = (firstLate + prefixPopulation wire late marks time n hn) +
        inputCount (arrivals wire late marks n hn) time := by
          rw [add_assoc, conservation wire late marks hRegL hInfinite time n hn]
    _ ≤ _ := add_le_add le_rfl hOut

end ButterflyQueues.BypassWiredPrefixAccounting
