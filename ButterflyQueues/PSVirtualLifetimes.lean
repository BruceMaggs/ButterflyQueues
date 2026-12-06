module
public import ButterflyQueues.PSVirtualPattern
public import ButterflyQueues.PSClockJacobian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace ButterflyQueues.PSVirtualLifetimes

/-- The service received by a unit job after a virtual elapsed time. -/
def clip (t : ℝ) : ℝ := min 1 (max 0 t)

theorem clip_nonneg (t : ℝ) : 0 ≤ clip t := le_min zero_le_one (le_max_left _ _)
theorem clip_le_one (t : ℝ) : clip t ≤ 1 := min_le_left _ _

theorem clip_complement (t : ℝ) : clip (1 - t) = 1 - clip t := by
  unfold clip
  by_cases h0 : t ≤ 0
  · rw [max_eq_left h0, min_eq_right zero_le_one,
      max_eq_right (by linarith : 0 ≤ 1 - t), min_eq_left (by linarith : 1 ≤ 1 - t)]
    ring
  · by_cases h1 : 1 ≤ t
    · rw [max_eq_right (by linarith : 0 ≤ t), min_eq_left h1,
        max_eq_left (by linarith : 1 - t ≤ 0), min_eq_right zero_le_one]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ t), min_eq_right (by linarith : t ≤ 1),
        max_eq_right (by linarith : 0 ≤ 1 - t), min_eq_right (by linarith : 1 - t ≤ 1)]

def clock {n : ℕ} (births : Fin n → ℝ) (s : ℝ) : ℝ := ∑ i, clip (s - births i)
def reverse {n : ℕ} (last : ℝ) (births : Fin n → ℝ) : Fin n → ℝ :=
  fun i => last - births i.rev

theorem reverse_involutive {n : ℕ} (last : ℝ) : Function.Involutive (reverse (n := n) last) := by
  intro births
  funext i
  simp [reverse]

theorem continuous_clock {n : ℕ} (births : Fin n → ℝ) : Continuous (clock births) := by
  unfold clock clip
  fun_prop

theorem clock_reflected {n : ℕ} (last : ℝ) (births : Fin n → ℝ) (s : ℝ) :
    clock (reverse last births) (last + 1 - s) = (n : ℝ) - clock births s := by
  classical
  have hterm (i : Fin n) :
      clip (last + 1 - s - reverse last births i) = 1 - clip (s - births i.rev) := by
    have he : last + 1 - s - reverse last births i = 1 - (s - births i.rev) := by
      unfold reverse
      ring
    rw [he, clip_complement]
  unfold clock
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i => clip (s - births i))

def arrival {n : ℕ} (births : Fin n → ℝ) (i : Fin n) : ℝ := clock births (births i)
def departure {n : ℕ} (births : Fin n → ℝ) (i : Fin n) : ℝ := clock births (births i + 1)

/-- Physical arrival/departure reflection for unit PS virtual lifetimes. -/
theorem arrival_reflected {n : ℕ} (last : ℝ) (births : Fin n → ℝ) (i : Fin n) :
    arrival (reverse last births) i.rev = (n : ℝ) - departure births i := by
  unfold arrival departure
  have he : reverse last births i.rev = last + 1 - (births i + 1) := by
    simp only [reverse, Fin.rev_rev]
    ring
  rw [he, clock_reflected]

theorem departure_reflected {n : ℕ} (last : ℝ) (births : Fin n → ℝ) (i : Fin n) :
    departure (reverse last births) i.rev = (n : ℝ) - arrival births i := by
  unfold arrival departure
  have he : reverse last births i.rev + 1 = last + 1 - births i := by
    simp only [reverse, Fin.rev_rev]
    ring
  rw [he, clock_reflected]
end ButterflyQueues.PSVirtualLifetimes