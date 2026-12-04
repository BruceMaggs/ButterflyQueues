module
public import ButterflyQueues.FifoRate
public import ButterflyQueues.BilateralRates

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ButterflyQueues.FifoInitialState

/-- Clearance is the finite time at which all initially queued work finishes.
Every subsequently arriving job requires one unit of work. -/
def departure (arrival : ℕ → ℝ) (clearance : ℝ) : ℕ → ℝ
  | 0 => max (arrival 0) clearance + 1
  | n + 1 => max (arrival (n + 1)) (departure arrival clearance n) + 1

@[simp] theorem departure_zero (arrival : ℕ → ℝ) (clearance : ℝ) :
    departure arrival clearance 0 = max (arrival 0) clearance + 1 := rfl

@[simp] theorem departure_succ (arrival : ℕ → ℝ) (clearance : ℝ) (n : ℕ) :
    departure arrival clearance (n + 1) = max (arrival (n + 1)) (departure arrival clearance n) + 1 := rfl

theorem empty_eq (arrival : ℕ → ℝ) : departure arrival 0 = fifoDeparture arrival := by
  funext n
  induction n with
  | zero => simp only [departure_zero, fifoDeparture_zero]
  | succ n ih => rw [departure_succ, fifoDeparture_succ, ih]

theorem departure_eq_workload (arrival : ℕ → ℝ) (clearance : ℝ) (n : ℕ) :
    departure arrival clearance n = arrival n +
      Loynes.workload (unitWorkNetInput arrival) (max 0 (clearance - arrival 0)) n + 1 := by
  induction n with
  | zero =>
    simp only [departure_zero, Loynes.workload]
    rw [add_max, add_zero]
    congr 1
    congr 1
    ring
  | succ n ih =>
    rw [departure_succ, ih, Loynes.workload, add_max, add_zero]
    congr 1
    congr 1
    unfold unitWorkNetInput
    ring

theorem nonnegative_workload (z : ℕ → ℝ) (initial : ℝ) (hInitial : 0 ≤ initial) (n : ℕ) :
    0 ≤ Loynes.workload z initial n := by
  cases n with
  | zero => exact hInitial
  | succ n => exact le_max_left _ _

/-- Exact loss of arbitrary finite initial workload under negative forward
drift. No independence between the two initial values and input is needed. -/
theorem eventually_departure_eq (arrival : ℕ → ℝ) (first second : ℝ)
    (hDrift : Tendsto (Loynes.forwardSum (unitWorkNetInput arrival)) atTop atBot) :
    ∀ᶠ n in atTop, departure arrival first n = departure arrival second n := by
  filter_upwards [Loynes.eventually_couple (unitWorkNetInput arrival)
    (max 0 (first - arrival 0)) (max 0 (second - arrival 0))
    (le_max_left _ _) (le_max_left _ _) hDrift] with n hn
  rw [departure_eq_workload, departure_eq_workload, hn]

theorem eventually_departure_eq_of_average (arrival : ℕ → ℝ) (mean : ℝ)
    (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean)) (first second : ℝ) :
    ∀ᶠ n in atTop, departure arrival first n = departure arrival second n :=
  eventually_departure_eq arrival first second (unitWork_forward_drift arrival mean hLoad hMean)

def prefixClearance (arrival : ℕ → ℝ) (clearance : ℝ) : ℕ → ℝ
  | 0 => clearance
  | n + 1 => departure arrival clearance n

theorem departure_restart (arrival : ℕ → ℝ) (clearance : ℝ) (offset n : ℕ) :
    departure arrival clearance (n + offset) =
      departure (fun j => arrival (j + offset)) (prefixClearance arrival clearance offset) n := by
  induction n with
  | zero =>
    cases offset with
    | zero => rfl
    | succ offset => simp only [Nat.zero_add, departure_succ, departure_zero, prefixClearance]
  | succ n ih =>
    rw [show n + 1 + offset = (n + offset) + 1 by omega, departure_succ, ih, departure_succ]
    rw [show n + 1 + offset = n + offset + 1 by omega]

/-- Different finite input prefixes and different finite initial states are
both forgotten once the common arrival tail has mean gap greater than one. -/
theorem eventually_departure_eq_of_equal_tails
    (left right : ℕ → ℝ) (first second : ℝ) (a b : ℕ)
    (hTail : ∀ n, left (n + a) = right (n + b))
    (mean : ℝ) (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => left (n + a) / (n : ℝ)) atTop (𝓝 mean)) :
    ∀ᶠ n in atTop, departure left first (n + a) = departure right second (n + b) := by
  have hArrival : (fun n => right (n + b)) = fun n => left (n + a) := funext (fun n => (hTail n).symm)
  have h := eventually_departure_eq_of_average (fun n => left (n + a)) mean hLoad hMean
    (prefixClearance left first a) (prefixClearance right second b)
  filter_upwards [h] with n hn
  rw [departure_restart, departure_restart, hArrival]
  exact hn

theorem departure_average (arrival : ℕ → ℝ) (clearance mean : ℝ) (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => arrival n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto (fun n => departure arrival clearance n / (n : ℝ)) atTop (𝓝 mean) := by
  have h := eventually_departure_eq_of_average arrival mean hLoad hMean clearance 0
  have hEq : (fun n => fifoDeparture arrival n / (n : ℝ)) =ᶠ[atTop]
      fun n => departure arrival clearance n / (n : ℝ) := by
    filter_upwards [h] with n hn
    rw [← empty_eq arrival, hn]
  exact (fifoDeparture_average arrival mean hLoad hMean).congr' hEq

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_departure (arrival : Ω → ℕ → ℝ) (clearance : Ω → ℝ)
    (hArrival : ∀ n, Measurable (fun ω => arrival ω n)) (hClearance : Measurable clearance) (n : ℕ) :
    Measurable (fun ω => departure (arrival ω) (clearance ω) n) := by
  induction n with
  | zero => exact ((hArrival 0).max hClearance).add measurable_const
  | succ n ih => exact ((hArrival (n + 1)).max ih).add measurable_const

end ButterflyQueues.FifoInitialState
