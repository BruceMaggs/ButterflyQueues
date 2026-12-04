module
public import ButterflyQueues.DownstreamCoupling
public import ButterflyQueues.StationaryRouting

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory Filter
open scoped Topology

namespace ButterflyQueues.TailCoupling

theorem measurable_merge {Ω : Type*} [MeasurableSpace Ω]
    (a b : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n))
    (hb : ∀ n, Measurable (fun ω => b ω n)) (n : ℕ) :
    Measurable (fun ω => mergeArrivals (a ω) (b ω) n) := by
  induction n generalizing a b with
  | zero => simpa only [mergeArrivals_zero] using (ha 0).min (hb 0)
  | succ n ih =>
      have hLeft : Measurable (fun ω => mergeArrivals (arrivalTail (a ω)) (b ω) n) :=
        ih (fun ω => arrivalTail (a ω)) b
          (fun j => by simpa only [arrivalTail_apply] using ha (j + 1)) hb
      have hRight : Measurable (fun ω => mergeArrivals (a ω) (arrivalTail (b ω)) n) :=
        ih a (fun ω => arrivalTail (b ω)) ha
          (fun j => by simpa only [arrivalTail_apply] using hb (j + 1))
      simpa only [mergeArrivals_succ] using hLeft.max hRight

theorem measurable_select {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → ℕ → ℝ) (marks : Ω → ℕ → Bool)
    (ha : ∀ n, Measurable (fun ω => a ω n))
    (hm : ∀ n, Measurable (fun ω => marks ω n)) (port : Bool) (n : ℕ) :
    Measurable (fun ω => a ω (Nat.nth (fun k => marks ω k = port) n)) := by
  have hIndex := BilateralSelection.measurable_nth
    (fun ω k => marks ω k = port) (fun k => (measurableSet_singleton port).preimage (hm k)) n
  have hEval : Measurable (fun pair : ℕ × Ω => a pair.2 pair.1) :=
    measurable_from_prod_countable_right ha
  exact hEval.comp (hIndex.prodMk measurable_id)

theorem measurable_output {Ω : Type*} [MeasurableSpace Ω] (initial : InitialQueue)
    (a : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n)) (n : ℕ) :
    Measurable (fun ω => output initial (a ω) n) := by
  by_cases hn : n < initial.past.length
  · have hFunction : (fun ω => output initial (a ω) n) = fun _ => initial.past[n] := by
      funext ω
      simp only [output, prepend, dite_eq_left hn]
    rw [hFunction]
    exact measurable_const
  · have hFunction : (fun ω => output initial (a ω) n) = fun ω =>
        FifoInitialState.departure (a ω) initial.clearance (n - initial.past.length) := by
      funext ω
      simp only [output, prepend, dite_eq_right hn]
    rw [hFunction]
    exact FifoInitialState.measurable_departure a (fun _ => initial.clearance) ha measurable_const _

theorem forward_average_int_shift (a : ℤ → ℝ) (mean : ℝ)
    (h : Tendsto (fun n : ℕ => a (n : ℤ) / (n : ℝ)) atTop (𝓝 mean)) (c : ℤ) :
    Tendsto (fun n : ℕ => a (c + (n : ℤ)) / (n : ℝ)) atTop (𝓝 mean) := by
  by_cases hc : 0 ≤ c
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc
    have hShift := BilateralRates.average_add (fun n : ℕ => a (n : ℤ)) mean h k
    apply hShift.congr'
    exact Eventually.of_forall (fun n => by
      have hIndex : ((n + k : ℕ) : ℤ) = (k : ℤ) + (n : ℤ) := by omega
      change a ((n + k : ℕ) : ℤ) / (n : ℝ) = a ((k : ℤ) + (n : ℤ)) / (n : ℝ)
      rw [hIndex])
  · let k := (-c).toNat
    have hShift := BilateralRates.average_sub (fun n : ℕ => a (n : ℤ)) mean h k
    apply hShift.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    congr 2
    rw [Int.ofNat_sub hn]
    dsimp [k]
    omega

end ButterflyQueues.TailCoupling
