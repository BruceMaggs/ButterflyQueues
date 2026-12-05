module
public import ButterflyQueues.FiniteCountingWindows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ButterflyQueues.PacketCountAccounting
open FiniteCountingWindows

/-- Each queue's own packet labels are used only within that queue.
No matching of packet identities between service disciplines is required. -/
def population (arrival departure : ℕ → ℝ) (t : ℝ) : ENNReal :=
  ∑' j : ℕ, if arrival j ≤ t ∧ t < departure j then 1 else 0

/-- Pathwise conservation, including events tied at the observation
time. Departures are counted at the time they occur. -/
theorem conservation (arrival departure : ℕ → ℝ) (hCausal : ∀ n, arrival n ≤ departure n) (t : ℝ) :
    population arrival departure t + natMeasure departure (Iic t) = natMeasure arrival (Iic t) := by
  classical
  unfold population natMeasure
  rw [Measure.sum_apply _ measurableSet_Iic, Measure.sum_apply _ measurableSet_Iic, ← tsum_add]
  apply tsum_congr
  intro n
  simp only [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, Pi.one_apply, mem_Iic]
  by_cases hA : arrival n ≤ t
  · by_cases hD : departure n ≤ t
    · simp only [hA, not_lt.mpr hD, hD, true_and, ite_false, ite_true, zero_add]
    · simp only [hA, lt_of_not_ge hD, hD, true_and, ite_false, ite_true, add_zero]
  · have hD : ¬departure n ≤ t := fun h => hA ((hCausal n).trans h)
    simp only [hA, hD, false_and, ite_false, add_zero]

/-- With finite external arrivals, greater cumulative departures imply
smaller population. No convergence of expectations is used. -/
theorem population_le_of_departure_counts (arrival first second : ℕ → ℝ)
    (hFirst : ∀ n, arrival n ≤ first n) (hSecond : ∀ n, arrival n ≤ second n) (t : ℝ)
    (hFinite : natMeasure arrival (Iic t) ≠ ⊤)
    (hDepartures : natMeasure second (Iic t) ≤ natMeasure first (Iic t)) :
    population arrival first t ≤ population arrival second t := by
  have hF := conservation arrival first hFirst t
  have hS := conservation arrival second hSecond t
  have hLe : natMeasure first (Iic t) ≤ natMeasure arrival (Iic t) := by
    rw [← hF]
    exact le_add_of_nonneg_left (by exact zero_le)
  have hNotTop : natMeasure first (Iic t) ≠ ⊤ := ne_top_of_le_ne_top hFinite hLe
  apply ENNReal.le_of_add_le_add_right hNotTop
  rw [hF]
  rw [← hS]
  exact add_le_add le_rfl hDepartures

/-- Coordinatewise earlier chronological completions give greater
departure counts, even when the corresponding packet identities differ. -/
theorem counts_antitone {early late : ℕ → ℝ} (h : ∀ n, early n ≤ late n) (t : ℝ) :
    natMeasure late (Iic t) ≤ natMeasure early (Iic t) := by
  unfold natMeasure
  rw [Measure.sum_apply _ measurableSet_Iic, Measure.sum_apply _ measurableSet_Iic]
  apply tsum_le_tsum
  intro n
  simp only [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, Pi.one_apply, mem_Iic]
  by_cases hl : late n ≤ t
  · simp only [hl, (h n).trans hl, ite_true]
    exact le_rfl
  · simp only [hl, ite_false]
    exact zero_le
end ButterflyQueues.PacketCountAccounting
