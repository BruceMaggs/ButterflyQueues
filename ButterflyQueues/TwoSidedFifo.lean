module
public import ButterflyQueues.Loynes
public import ButterflyQueues.FifoRate

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# FIFO service from the infinite past

Arrival labels range over all integers. Departures are constructed from the
Loynes workload; a backward rate condition makes them finite and proves the
FIFO recurrence. Real-time translation and integer relabeling are separate
operations. No stationary queue or departure law is assumed.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace ButterflyQueues.TwoSidedFifo

def increment (arrival : ℤ → ℝ) (i : ℤ) : ℝ :=
  1 - (arrival (i + 1) - arrival i)

noncomputable def waiting (arrival : ℤ → ℝ) (i : ℤ) : ℝ :=
  Loynes.backwardWorkload (increment arrival) i

noncomputable def departure (arrival : ℤ → ℝ) (i : ℤ) : ℝ :=
  arrival i + waiting arrival i + 1

def BackwardStable (arrival : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, Tendsto (Loynes.pastSum (increment arrival) i) atTop atBot

theorem pastSum_eq (arrival : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    Loynes.pastSum (increment arrival) i n =
      (n : ℝ) + arrival (i - (n : ℤ)) - arrival i := by
  induction n with
  | zero => simp [Loynes.pastSum]
  | succ n ih =>
      simp only [Loynes.pastSum, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      unfold increment
      have hIndex : i - 1 - (n : ℤ) + 1 = i - (n : ℤ) := by omega
      have hPrevious : i - 1 - (n : ℤ) = i - ((n + 1 : ℕ) : ℤ) := by omega
      rw [hIndex, hPrevious]
      push_cast
      ring

theorem backwardStable_of_average (arrival : ℤ → ℝ) (mean : ℝ) (hLoad : 1 < mean)
    (hPast : ∀ i : ℤ, Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean))) : BackwardStable arrival := by
  intro i
  have hConstant : Tendsto (fun n : ℕ => arrival i / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hAverage := (tendsto_const_nhds (x := (1 : ℝ))).add (hPast i) |>.sub hConstant
  simp only [sub_zero] at hAverage
  apply Loynes.drift_of_negative_average _ (1 + -mean) (by linarith)
  apply hAverage.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [pastSum_eq, sub_div, add_div,
    div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]

theorem waiting_nonneg (arrival : ℤ → ℝ) (hStable : BackwardStable arrival) (i : ℤ) :
    0 ≤ waiting arrival i :=
  Loynes.backwardWorkload_nonneg _ i (Loynes.pastSum_bounded _ i (hStable i))

theorem waiting_recursion (arrival : ℤ → ℝ) (hStable : BackwardStable arrival) (i : ℤ) :
    waiting arrival (i + 1) =
      max 0 (waiting arrival i + 1 - (arrival (i + 1) - arrival i)) := by
  have h := Loynes.backwardWorkload_recursion (increment arrival) i
    (Loynes.pastSum_bounded _ i (hStable i))
    (Loynes.pastSum_bounded _ (i + 1) (hStable (i + 1)))
  simpa only [waiting, increment, add_sub_assoc] using h

theorem departure_recursion (arrival : ℤ → ℝ) (hStable : BackwardStable arrival) (i : ℤ) :
    departure arrival (i + 1) = max (arrival (i + 1)) (departure arrival i) + 1 := by
  unfold departure
  rw [waiting_recursion arrival hStable i, add_max, add_zero]
  congr 1
  congr 1
  ring

theorem arrival_add_one_le_departure (arrival : ℤ → ℝ)
    (hStable : BackwardStable arrival) (i : ℤ) :
    arrival i + 1 ≤ departure arrival i := by
  have h := waiting_nonneg arrival hStable i
  unfold departure
  linarith

theorem departure_succ_ge (arrival : ℤ → ℝ) (hStable : BackwardStable arrival) (i : ℤ) :
    departure arrival i + 1 ≤ departure arrival (i + 1) := by
  rw [departure_recursion arrival hStable i]
  exact add_le_add (le_max_right _ _) le_rfl

/-- The remote-past solution is the least all-time solution of the FIFO
recurrence; an extra workload cannot have been introduced at minus infinity. -/
theorem departure_le_of_recursion (arrival other : ℤ → ℝ)
    (hOther : ∀ i, other (i + 1) = max (arrival (i + 1)) (other i) + 1) (i : ℤ) :
    departure arrival i ≤ other i := by
  have hRelease : ∀ j, arrival j + 1 ≤ other j := by
    intro j
    have h := hOther (j - 1)
    rw [show j - 1 + 1 = j by omega] at h
    rw [h]
    exact add_le_add (le_max_left _ _) le_rfl
  have hCapacity : ∀ j, other j + 1 ≤ other (j + 1) := by
    intro j
    rw [hOther j]
    exact add_le_add (le_max_right _ _) le_rfl
  have hBound : ∀ n : ℕ, ∀ j : ℤ,
      arrival (j - (n : ℤ)) + (n : ℝ) + 1 ≤ other j := by
    intro n
    induction n with
    | zero => intro j; simpa using hRelease j
    | succ n ih =>
        intro j
        have hPast := ih (j - 1)
        have hStep := hCapacity (j - 1)
        rw [show j - 1 + 1 = j by omega] at hStep
        have hIndex : j - 1 - (n : ℤ) = j - ((n + 1 : ℕ) : ℤ) := by omega
        rw [hIndex] at hPast
        push_cast at hPast ⊢
        linarith
  have hWaiting : waiting arrival i ≤ other i - arrival i - 1 := by
    apply ciSup_le
    intro n
    rw [pastSum_eq]
    have h := hBound n i
    linarith
  unfold departure
  linarith

/-- A uniform linear bound on past arrivals bounds the entire remote-past
departure construction, including all possible older busy periods. -/
theorem departure_past_linear_bound (arrival : ℤ → ℝ) (i : ℤ) (slope constant : ℝ)
    (hSlope : 1 ≤ slope)
    (hArrival : ∀ n : ℕ, arrival (i - (n : ℤ)) ≤ constant - slope * (n : ℝ))
    (n : ℕ) : departure arrival (i - (n : ℤ)) ≤ constant - slope * (n : ℝ) + 1 := by
  have hWaiting : waiting arrival (i - (n : ℤ)) ≤
      constant - slope * (n : ℝ) - arrival (i - (n : ℤ)) := by
    apply ciSup_le
    intro k
    rw [pastSum_eq]
    have h := hArrival (n + k)
    have hIndex : i - ((n + k : ℕ) : ℤ) = i - (n : ℤ) - (k : ℤ) := by omega
    rw [hIndex] at h
    push_cast at h
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  unfold departure
  linarith

/-- FIFO preserves the backward long-run mean gap. This is the rate result
needed when constructing later queues from the remote past. -/
theorem departure_past_average (arrival : ℤ → ℝ) (hStable : BackwardStable arrival)
    (i : ℤ) (mean : ℝ) (hLoad : 1 < mean)
    (hPast : Tendsto (fun n : ℕ => arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean))) :
    Tendsto (fun n : ℕ => departure arrival (i - (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (-mean)) := by
  apply tendsto_order.mpr
  constructor
  · intro lower hLower
    filter_upwards [(tendsto_order.mp hPast).1 lower hLower,
      eventually_gt_atTop (0 : ℕ)] with n hn hN
    have hDeparture := arrival_add_one_le_departure arrival hStable (i - (n : ℤ))
    exact hn.trans_le (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  · intro upper hUpper
    let slope := (mean + max 1 (-upper)) / 2
    have hMax : max 1 (-upper) < mean := max_lt hLoad (by linarith)
    have hSlope : 1 < slope := by
      have h := le_max_left (1 : ℝ) (-upper)
      dsimp [slope]
      linarith
    have hSlopeMean : slope < mean := by dsimp [slope]; linarith
    have hSlopeUpper : -slope < upper := by
      have h := le_max_right (1 : ℝ) (-upper)
      dsimp [slope]
      linarith
    obtain ⟨constant, _, hEnvelope⟩ := ButterflyQueues.arrival_linear_envelope
      (fun n : ℕ => arrival (i - (n : ℤ))) (-mean) (-slope) hPast (by linarith)
    have hPastBound : ∀ n : ℕ,
        departure arrival (i - (n : ℤ)) ≤ constant - slope * (n : ℝ) + 1 := by
      apply departure_past_linear_bound arrival i slope constant hSlope.le
      intro n
      have h := hEnvelope n
      nlinarith
    have hSmall : Tendsto (fun n : ℕ => (constant + 1) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.mp hSmall).2 (upper + slope) (by linarith),
      eventually_gt_atTop (0 : ℕ)] with n hn hN
    have hBound := div_le_div_of_nonneg_right (hPastBound n) (Nat.cast_nonneg n)
    have hIdentity : (constant - slope * (n : ℝ) + 1) / (n : ℝ) =
        -slope + (constant + 1) / (n : ℝ) := by
      have hNReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      rw [show constant - slope * (n : ℝ) + 1 =
        (-slope) * (n : ℝ) + (constant + 1) by ring,
        add_div, mul_div_cancel_right₀ _ hNReal]
    rw [hIdentity] at hBound
    exact hBound.trans_lt (by linarith only [hn])

/-- The constructed output can feed a second unit FIFO queue: its backward
net input still tends to minus infinity. This uses backward drift directly,
without requiring independent gaps or a finite mean stationary workload. -/
theorem departure_backwardStable (arrival : ℤ → ℝ) (hStable : BackwardStable arrival) :
    BackwardStable (departure arrival) := by
  intro i
  apply tendsto_atBot.mpr
  intro bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atBot.mp (hStable i))
    (bound + departure arrival i - arrival i - 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hWaiting : waiting arrival (i - (n : ℤ)) ≤
      bound + departure arrival i - (n : ℝ) - arrival (i - (n : ℤ)) - 1 := by
    apply ciSup_le
    intro k
    have h := hN (n + k) (by omega)
    rw [pastSum_eq] at h ⊢
    have hIndex : i - ((n + k : ℕ) : ℤ) = i - (n : ℤ) - (k : ℤ) := by omega
    rw [hIndex] at h
    push_cast at h
    linarith
  rw [pastSum_eq]
  unfold departure at hWaiting ⊢
  linarith

/-- A finite lookback of `n` arrivals, with zero workload at its left edge. -/
def truncatedWaiting (arrival : ℤ → ℝ) (i : ℤ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (truncatedWaiting arrival i n) (Loynes.pastSum (increment arrival) i (n + 1))

theorem truncatedWaiting_nonneg (arrival : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    0 ≤ truncatedWaiting arrival i n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem truncatedWaiting_time_step (arrival : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    truncatedWaiting arrival (i + 1) (n + 1) =
      max 0 (truncatedWaiting arrival i n + increment arrival i) := by
  induction n with
  | zero => simp [truncatedWaiting, Loynes.pastSum]
  | succ n ih =>
      change max (truncatedWaiting arrival (i + 1) (n + 1))
        (Loynes.pastSum (increment arrival) (i + 1) ((n + 1) + 1)) =
          max 0 (max (truncatedWaiting arrival i n)
            (Loynes.pastSum (increment arrival) i (n + 1)) + increment arrival i)
      rw [ih, Loynes.pastSum_succ]
      rw [← max_add_add_right]
      exact max_assoc (0 : ℝ) _ _

/-- The finite-lookback construction is exactly the existing empty-start
Lindley queue driven by that finite segment of the input. -/
theorem truncatedWaiting_eq_workload (arrival : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    truncatedWaiting arrival i n = Loynes.workload
      (fun k : ℕ => increment arrival (i - (n : ℤ) + (k : ℤ))) 0 n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      have hTime := truncatedWaiting_time_step arrival (i - 1) n
      rw [show i - 1 + 1 = i by omega] at hTime
      rw [hTime, ih (i - 1)]
      have hPrefix : (fun k : ℕ => increment arrival (i - 1 - (n : ℤ) + (k : ℤ))) =
          (fun k : ℕ => increment arrival (i - ((n + 1 : ℕ) : ℤ) + (k : ℤ))) := by
        funext k
        congr 1
        omega
      rw [hPrefix]
      change max 0 (Loynes.workload _ 0 n + increment arrival (i - 1)) =
        max 0 (Loynes.workload _ 0 n + increment arrival (i - ((n + 1 : ℕ) : ℤ) + (n : ℤ)))
      rw [show i - ((n + 1 : ℕ) : ℤ) + (n : ℤ) = i - 1 by omega]

theorem pastSum_le_truncatedWaiting (arrival : ℤ → ℝ) (i : ℤ) (n k : ℕ) (h : k ≤ n) :
    Loynes.pastSum (increment arrival) i k ≤ truncatedWaiting arrival i n := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      simp [truncatedWaiting, Loynes.pastSum]
  | succ n ih =>
      by_cases hk : k ≤ n
      · exact (ih hk).trans (le_max_left _ _)
      · have hk' : k = n + 1 := by omega
        subst k
        exact le_max_right _ _

theorem truncatedWaiting_le_waiting (arrival : ℤ → ℝ) (hStable : BackwardStable arrival)
    (i : ℤ) (n : ℕ) : truncatedWaiting arrival i n ≤ waiting arrival i := by
  induction n with
  | zero => exact waiting_nonneg arrival hStable i
  | succ n ih =>
      exact max_le ih (le_ciSup (Loynes.pastSum_bounded _ i (hStable i)) (n + 1))

/-- Backward drift gives exact eventual agreement with a finite lookback,
not merely convergence of approximating distributions. -/
theorem eventually_truncatedWaiting_eq (arrival : ℤ → ℝ) (hStable : BackwardStable arrival)
    (i : ℤ) : ∀ᶠ n in atTop, truncatedWaiting arrival i n = waiting arrival i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atBot.mp (hStable i)) 0)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply le_antisymm (truncatedWaiting_le_waiting arrival hStable i n)
  apply ciSup_le
  intro k
  by_cases hk : k ≤ n
  · exact pastSum_le_truncatedWaiting arrival i n k hk
  · exact (hN k (by omega)).trans (truncatedWaiting_nonneg arrival i n)

theorem increment_translate (arrival : ℤ → ℝ) (shift : ℝ) :
    increment (fun i => arrival i + shift) = increment arrival := by
  funext i
  simp only [increment]
  ring

theorem waiting_translate (arrival : ℤ → ℝ) (shift : ℝ) (i : ℤ) :
    waiting (fun j => arrival j + shift) i = waiting arrival i := by
  unfold waiting
  rw [increment_translate]

theorem departure_translate (arrival : ℤ → ℝ) (shift : ℝ) (i : ℤ) :
    departure (fun j => arrival j + shift) i = departure arrival i + shift := by
  simp only [departure, waiting_translate]
  ring

theorem increment_relabel (arrival : ℤ → ℝ) (shift : ℤ) :
    increment (fun i => arrival (i + shift)) = fun i => increment arrival (i + shift) := by
  funext i
  simp only [increment]
  congr 2
  congr 1
  omega

theorem waiting_relabel (arrival : ℤ → ℝ) (shift i : ℤ) :
    waiting (fun j => arrival (j + shift)) i = waiting arrival (i + shift) := by
  unfold waiting
  rw [increment_relabel, Loynes.backwardWorkload_shift]

theorem departure_relabel (arrival : ℤ → ℝ) (shift i : ℤ) :
    departure (fun j => arrival (j + shift)) i = departure arrival (i + shift) := by
  simp only [departure, waiting_relabel]

theorem measurable_waiting {Ω : Type*} [MeasurableSpace Ω]
    (arrival : Ω → ℤ → ℝ) (hArrival : ∀ i, Measurable (fun ω => arrival ω i)) (i : ℤ) :
    Measurable (fun ω => waiting (arrival ω) i) := by
  apply Loynes.measurable_backwardWorkload
  intro j
  exact measurable_const.sub ((hArrival (j + 1)).sub (hArrival j))

theorem measurable_departure {Ω : Type*} [MeasurableSpace Ω]
    (arrival : Ω → ℤ → ℝ) (hArrival : ∀ i, Measurable (fun ω => arrival ω i)) (i : ℤ) :
    Measurable (fun ω => departure (arrival ω) i) :=
  ((hArrival i).add (measurable_waiting arrival hArrival i)).add measurable_const

end ButterflyQueues.TwoSidedFifo
