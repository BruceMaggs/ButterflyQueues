module
public import ButterflyQueues.CycleMeasureWindow
public import ButterflyQueues.PSRunCoupling
public import ButterflyQueues.PSIndexedReplay
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSSourceWindow
open BilateralRenewal

theorem sum_interval (f : ℤ → Measure ℝ) (first : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.Icc first (first + n), f i) = Measure.sum (fun j : Fin (n + 1) => f (first + j)) := by
  rw [Measure.sum_fintype]
  symm
  apply Finset.sum_bij (fun (j : Fin (n + 1)) _ => first + (j.val : ℤ))
  · intro j hj
    simp only [Finset.mem_Icc]
    constructor <;> omega
  · intro i hi j hj he
    apply Fin.ext
    omega
  · intro i hi
    refine ⟨⟨(i - first).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · simp only [Finset.mem_Icc] at hi
      omega
    · change first + ((i - first).toNat : ℤ) = i
      simp only [Finset.mem_Icc] at hi
      omega
  · intro i hi
    rfl

theorem restrict_source {gaps : Gaps} {left right phase : ℝ} {first : ℤ} {n : ℕ}
    (hLeft : PSStationaryState.Bracket gaps left (first - 1))
    (hRight : PSStationaryState.Bracket gaps right (first + n)) :
    (state (gaps, phase)).restrict (Ioc (left - phase) (right - phase)) =
      Measure.sum (fun j : Fin (n + 1) => Measure.dirac (anchor gaps (first + j) - phase)) := by
  have hFirst : left < anchor gaps first := by
    simpa only [PSStationaryState.Bracket, sub_add_cancel] using hLeft.2
  have hMembership (i : ℤ) : anchor gaps i - phase ∈ Ioc (left - phase) (right - phase) ↔
      i ∈ Finset.Icc first (first + n) := by
    constructor
    · intro ht
      apply Finset.mem_Icc.mpr
      constructor
      · by_contra hi
        have hLe := anchor_monotone gaps (show i ≤ first - 1 by omega)
        have hb := hLeft.1
        exact (not_lt_of_ge (by linarith : anchor gaps i - phase ≤ left - phase)) ht.1
      · by_contra hi
        have hLe := anchor_monotone gaps (show first + (n : ℤ) + 1 ≤ i by omega)
        have hb := hRight.2
        exact (not_lt_of_ge ht.2) (by linarith : right - phase < anchor gaps i - phase)
    · intro hi
      obtain ⟨hLo, hHi⟩ := Finset.mem_Icc.mp hi
      have hLo' := anchor_monotone gaps hLo
      have hHi' := anchor_monotone gaps hHi
      have hr := hRight.1
      constructor <;> linarith
  rw [state, ← sum_interval (fun i => Measure.dirac (anchor gaps i - phase)) first n]
  apply CycleMeasureWindow.restrict_finite _ _ measurableSet_Ioc
  · intro i hi
    simp [restrict_dirac, (hMembership i).mpr hi]
  · intro i hi
    have hn : anchor gaps i - phase ∉ Ioc (left - phase) (right - phase) :=
      fun h => hi ((hMembership i).mp h)
    simp [restrict_dirac, hn]
theorem shifted_source {gaps : Gaps} {left right phase : ℝ} {first : ℤ} {n : ℕ}
    (hLeft : PSStationaryState.Bracket gaps left (first - 1))
    (hRight : PSStationaryState.Bracket gaps right (first + n)) :
    ((state (gaps, phase)).restrict (Ioc (left - phase) (right - phase))).map
      (fun x => x + phase - left) =
      FiniteCounting.counting (List.ofFn (fun j : Fin (n + 1) => anchor gaps (first + j) - left)) := by
  rw [restrict_source hLeft hRight,
    Measure.map_sum (show Measurable (fun x : ℝ => x + phase - left) from by fun_prop).aemeasurable,
    PSBusyInputSkeleton.counting_ofFn]
  apply congrArg Measure.sum
  funext j
  rw [Measure.map_dirac' (by fun_prop)]
  congr 1
  ring
end ButterflyQueues.PSSourceWindow