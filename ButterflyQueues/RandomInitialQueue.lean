module
public import ButterflyQueues.FiniteQueueMeasurability

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory

namespace ButterflyQueues.TailCoupling

def InitialQueue.code (initial : InitialQueue) : ℕ × (ℕ → ℝ) × ℝ :=
  (initial.past.length, (fun n => initial.past[n]?.getD 0), initial.clearance)

instance InitialQueue.measurableSpace : MeasurableSpace InitialQueue :=
  MeasurableSpace.comap InitialQueue.code inferInstance

theorem InitialQueue.measurable_code : Measurable InitialQueue.code := comap_measurable _

theorem InitialQueue.measurable_length : Measurable (fun initial : InitialQueue => initial.past.length) :=
  measurable_code.fst

theorem InitialQueue.measurable_past (n : ℕ) :
    Measurable (fun initial : InitialQueue => initial.past[n]?.getD 0) :=
  (measurable_pi_apply n).comp measurable_code.snd.fst

theorem InitialQueue.measurable_clearance : Measurable (fun initial : InitialQueue => initial.clearance) :=
  measurable_code.snd.snd

theorem measurable_nat_eval {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n))
    (index : Ω → ℕ) (hIndex : Measurable index) : Measurable (fun ω => a ω (index ω)) := by
  have hEval : Measurable (fun pair : ℕ × Ω => a pair.2 pair.1) :=
    measurable_from_prod_countable_right ha
  exact hEval.comp (hIndex.prodMk measurable_id)

/-- Random finite prefixes and finite clearance times are measurable without
requiring a uniform bound on the number of initially queued packets. -/
theorem measurable_random_output {Ω : Type*} [MeasurableSpace Ω]
    (initial : Ω → InitialQueue) (hInitial : Measurable initial)
    (a : Ω → ℕ → ℝ) (ha : ∀ n, Measurable (fun ω => a ω n)) (n : ℕ) :
    Measurable (fun ω => output (initial ω) (a ω) n) := by
  have hCount := InitialQueue.measurable_length.comp hInitial
  have hPast := (InitialQueue.measurable_past n).comp hInitial
  have hClearance := InitialQueue.measurable_clearance.comp hInitial
  have hDeparture (k : ℕ) : Measurable (fun ω => FifoInitialState.departure (a ω) (initial ω).clearance k) :=
    FifoInitialState.measurable_departure a _ ha hClearance k
  have hFuture := measurable_nat_eval _ hDeparture
    (fun ω => n - (initial ω).past.length) (measurable_const.sub hCount)
  have hFunction : (fun ω => output (initial ω) (a ω) n) = fun ω =>
      if n < (initial ω).past.length then (initial ω).past[n]?.getD 0
      else FifoInitialState.departure (a ω) (initial ω).clearance (n - (initial ω).past.length) := by
    funext ω
    by_cases hn : n < (initial ω).past.length
    · simp only [output, prepend, dite_eq_left hn, ite_eq_left hn,
        List.getElem?_eq_getElem hn, Option.getD_some]
    · simp only [output, prepend, dite_eq_right hn, ite_eq_right hn]
  rw [hFunction]
  exact Measurable.ite (measurableSet_lt measurable_const hCount) hPast hFuture

end ButterflyQueues.TailCoupling
