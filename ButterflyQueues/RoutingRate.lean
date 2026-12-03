module
public import ButterflyQueues.Routing
public import ButterflyQueues.Loynes

set_option linter.style.header false
@[expose] public section
open Filter
open scoped Topology

namespace ButterflyQueues

/-- Positive limiting routing frequency guarantees infinitely many selections. -/
theorem routing_infinite_of_density (predicate : ℕ → Prop) [DecidablePred predicate]
    (frequency : ℝ)
    (hPositive : 0 < frequency)
    (hDensity : Tendsto (fun n => (Nat.count predicate n : ℝ) / (n : ℝ))
      atTop (𝓝 frequency)) : (Set.ofPred predicate).Infinite := by
  have hCounts : Tendsto (fun n => (Nat.count predicate n : ℝ)) atTop atTop := by
    have hProduct := hDensity.pos_mul_atTop hPositive
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    apply hProduct.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  intro hFinite
  obtain ⟨n, hn⟩ := ((tendsto_atTop.mp hCounts) ((hFinite.toFinset.card : ℝ) + 1)).exists
  have hBound : (Nat.count predicate n : ℝ) ≤ (hFinite.toFinset.card : ℝ) := by
    exact_mod_cast Nat.count_le_card hFinite n
  linarith

theorem routing_index_average (predicate : ℕ → Prop) [DecidablePred predicate]
    (frequency : ℝ)
    (hPositive : 0 < frequency)
    (hDensity : Tendsto (fun n => (Nat.count predicate n : ℝ) / (n : ℝ))
      atTop (𝓝 frequency)) :
    Tendsto (fun n => (Nat.nth predicate n : ℝ) / (n : ℝ)) atTop (𝓝 frequency⁻¹) := by
  have hInfinite := routing_infinite_of_density predicate frequency hPositive hDensity
  have hNth := (Nat.nth_strictMono hInfinite).tendsto_atTop
  have hSubsequence := hDensity.comp hNth
  change Tendsto (fun n => (Nat.count predicate (Nat.nth predicate n) : ℝ) /
    (Nat.nth predicate n : ℝ)) atTop (𝓝 frequency) at hSubsequence
  simp only [Nat.count_nth_of_infinite hInfinite] at hSubsequence
  simpa only [inv_div] using hSubsequence.inv₀ hPositive.ne'

/-- Selecting a fraction `frequency` of the arrivals divides the mean gap by
that fraction. This pathwise statement allows arbitrary dependence between
arrival times and the routing sequence; only the two limits are needed. -/
theorem selectedArrival_average (arrival : ℕ → ℝ) (predicate : ℕ → Prop)
    [DecidablePred predicate]
    (mean frequency : ℝ) (hPositive : 0 < frequency)
    (hArrival : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean))
    (hDensity : Tendsto (fun n => (Nat.count predicate n : ℝ) / (n : ℝ))
      atTop (𝓝 frequency)) :
    Tendsto (fun n => arrival (Nat.nth predicate n) / (n : ℝ))
      atTop (𝓝 (mean * frequency⁻¹)) := by
  have hInfinite := routing_infinite_of_density predicate frequency hPositive hDensity
  have hNth := (Nat.nth_strictMono hInfinite).tendsto_atTop
  have hProduct := (hArrival.comp hNth).mul
    (routing_index_average predicate frequency hPositive hDensity)
  apply hProduct.congr'
  filter_upwards [hNth.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

theorem routedArrivals_coe_of_density (routing : ℕ → Bool) (port : Bool)
    (arrival : ℕ → ℝ) (frequency : ℝ) (hPositive : 0 < frequency)
    (hDensity : Tendsto (fun n => (Nat.count (fun i => routing i = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 frequency)) (n : ℕ) :
    routedArrivals routing port (fun i => (arrival i : WithTop ℝ)) n =
      (arrival (Nat.nth (fun i => routing i = port) n) : WithTop ℝ) := by
  have hInfinite := routing_infinite_of_density (fun i => routing i = port)
    frequency hPositive hDensity
  exact routedArrivals_eq_of_infinite routing port _ hInfinite n

end ButterflyQueues
