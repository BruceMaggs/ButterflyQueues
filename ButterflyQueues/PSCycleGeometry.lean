module
public import ButterflyQueues.PSRawCycles
public import ButterflyQueues.LCFSCycleFuture
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSCycleGeometry

def start (data : PSRawCycles.Base) (i : ℤ) : ℝ := PSCycles.busyStart (PSRawCycles.record data) i

theorem start_succ (data : PSRawCycles.Base) (i : ℤ) :
    start data (i + 1) = start data i + ((PSRawBusy.record (data.1 i)).1 : ℝ) + (data.2 i : ℝ) :=
  LCFSCycleFuture.busyStart_succ (PSRawCycles.record data) i

theorem start_monotone (data : PSRawCycles.Base) : Monotone (start data) :=
  LCFSCycleFuture.busyStart_monotone (PSRawCycles.record data)

theorem count_positive (raw : PSRawBusy.Raw) : 1 ≤ (PSRawBusy.record raw).1 := by
  cases raw with
  | inl x => exact le_rfl
  | inr data => change 1 ≤ data.1 + 2; omega

theorem start_step (data : PSRawCycles.Base) (i : ℤ) : start data i + 1 ≤ start data (i + 1) := by
  rw [start_succ]
  have hN : (1 : ℝ) ≤ (PSRawBusy.record (data.1 i)).1 := by exact_mod_cast count_positive (data.1 i)
  have hIdle := (data.2 i).coe_nonneg
  linarith

theorem start_nat_lower (data : PSRawCycles.Base) (n : ℕ) :
    start data 0 + n ≤ start data n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := start_step data n
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one] using (by linarith : start data 0 + ((n : ℝ) + 1) ≤ start data ((n : ℤ) + 1))

theorem start_neg_upper (data : PSRawCycles.Base) (n : ℕ) :
    start data (-(n : ℤ)) ≤ start data 0 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := start_step data (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at h
      push_cast at h ⊢
      linarith

theorem start_tendsto (data : PSRawCycles.Base) :
    Tendsto (fun n : ℕ => start data n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (b - start data 0)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hNM : (n : ℝ) ≤ m := by exact_mod_cast hm
  have h := start_nat_lower data m
  linarith

theorem start_neg_tendsto (data : PSRawCycles.Base) :
    Tendsto (fun n : ℕ => start data (-(n : ℤ))) atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (start data 0 - b)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hNM : (n : ℝ) ≤ m := by exact_mod_cast hm
  have h := start_neg_upper data m
  linarith
end ButterflyQueues.PSCycleGeometry