module
public import ButterflyQueues.BypassWiredNativeFifoHistory
public import ButterflyQueues.BypassStationaryRelabel
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassStationaryPrefix
open Butterfly JointStationaryNetwork BypassStationaryRelabel
variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem next_population (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : StatefulLayer d rate p) (stage : Fin d)
    (n : ℕ) (hn : n ≤ old.length) (t : ℝ)
    (sample : (BypassJointStationaryNetwork.next hr hp hp' hLoad old stage).base.Sample) :
    prefixPopulation n ((BypassJointStationaryNetwork.next hr hp hp' hLoad old stage).state t sample) =
      prefixPopulation n (old.state t (BypassJointStationaryNetwork.projection hr hp hp' hLoad old.base stage sample)) := by
  apply Finset.sum_congr rfl
  intro level _
  apply Finset.sum_congr rfl
  intro v _
  change FifoPopulationAccounting.countOfWork (if level.val = old.length then _ else _) = _
  rw [ite_eq_right (show level.val ≠ old.length by have := level.isLt; omega)]

theorem next_mean (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * p < 1) (old : StatefulLayer d rate p) (stage : Fin d)
    (n : ℕ) (hn : n ≤ old.length) (t : ℝ) :
    (∫⁻ sample, prefixPopulation n ((BypassJointStationaryNetwork.next hr hp hp' hLoad old stage).state t sample)
      ∂(BypassJointStationaryNetwork.next hr hp hp' hLoad old stage).base.measure) =
      ∫⁻ sample, prefixPopulation n (old.state t sample) ∂old.base.measure := by
  have hpull := BypassJointStationaryNetwork.projection_preserving hr hp hp' hLoad old.base stage
  have hm : Measurable (fun sample => prefixPopulation n (old.state t sample)) :=
    (measurable_prefixPopulation n).comp (measurable_state old t)
  exact (lintegral_congr (next_population hr hp hp' hLoad old stage n hn t)).trans
    (hpull.lintegral_comp hm)

/-- Enlarging a stationary butterfly does not change its previously
constructed prefix law or mean. This holds before proving finite means. -/
theorem native_mean (wire : Fin d → Fin d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (hLoad : (rate : ℝ) * p < 1)
    (m : ℕ) (hm : m < d) (n : ℕ) (hn : n ≤ m) (k : ℕ) (hk : k ≤ n + 1) (t : ℝ) :
    (∫⁻ sample, prefixPopulation k
      ((BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad m hm).reference.state t sample)
      ∂(BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad m hm).reference.base.measure) =
    ∫⁻ sample, prefixPopulation k
      ((BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad n (by omega)).reference.state t sample)
      ∂(BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad n (by omega)).reference.base.measure := by
  induction m with
  | zero =>
    have h : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases h : n = m + 1
    · subst n; rfl
    have hnm : n ≤ m := by omega
    calc
      _ = ∫⁻ sample, prefixPopulation k
          ((BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad m (by omega)).reference.state t sample)
          ∂(BypassWiredNativeFifoHistory.model wire hr hp hp' hLoad m (by omega)).reference.base.measure := by
        apply next_mean hr hp hp' hLoad
        rw [BypassWiredNativeFifoHistory.reference_length]
        omega
      _ = _ := ih (by omega) hnm

end ButterflyQueues.BypassStationaryPrefix
