module
public import ButterflyQueues.FifoPopulationAccounting
public import ButterflyQueues.StationaryWorkloadLaw
public import Mathlib.Data.Int.Interval
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.BilateralFifoPopulation
open TailCoupling TwoSidedMerge

def population (a d : ℤ → ℝ) (t : ℝ) : ENNReal :=
  ∑' i : ℤ, if a i ≤ t ∧ t < d i then 1 else 0

theorem cut_order (a d : Stream) (hRelease : ∀ i, a.time i ≤ d.time i) (t : ℝ) :
    timeCut d.time t ≤ timeCut a.time t := by
  apply (timeCut_spec d t _).mp
  exact ((timeCut_spec a t _).mpr le_rfl).trans_le (hRelease _)

theorem population_at_cut (a d : Stream) (t : ℝ) :
    population a.time d.time t = ((timeCut a.time t - timeCut d.time t).toNat : ENNReal) := by
  classical
  have hTerm (i : ℤ) : (a.time i ≤ t ∧ t < d.time i) ↔
      i ∈ Finset.Ico (timeCut d.time t) (timeCut a.time t) := by
    rw [Finset.mem_Ico, ← timeCut_spec d t i]
    have ha := timeCut_spec a t i
    constructor
    · rintro ⟨hA, hD⟩
      exact ⟨hD, lt_of_not_ge (fun hi => not_lt_of_ge hA (ha.mpr hi))⟩
    · rintro ⟨hD, hA⟩
      exact ⟨le_of_not_gt (fun hi => not_le_of_gt hA (ha.mp hi)), hD⟩
  unfold population
  simp_rw [hTerm]
  rw [tsum_eq_sum (s := Finset.Ico (timeCut d.time t) (timeCut a.time t))
    (fun i hi => ite_eq_right hi)]
  simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_self, Int.card_Ico]

/-- Exact customer count for a bilateral unit-work FIFO queue. This
includes the packet in service and uses arrival-inclusive, departure-exclusive
presence, including at simultaneous events. -/
theorem population_eq_ceil (a d : Stream) (hRelease : ∀ i, a.time i + 1 ≤ d.time i)
    (hRec : ∀ i, d.time (i + 1) = max (a.time (i + 1)) (d.time i) + 1) (t : ℝ) :
    population a.time d.time t = FifoPopulationAccounting.countOfWork
      (bilateralWorkload a.time d.time t) := by
  let b := timeCut d.time t
  let c := timeCut a.time t
  have hbc : b ≤ c := cut_order a d (fun i => by linarith [hRelease i]) t
  have hPast : d.time (b - 1) ≤ t := by
    apply le_of_not_gt
    intro h
    have := (timeCut_spec d t (b - 1)).mp h
    dsimp [b] at this
    omega
  have hCount : ∀ n : ℕ, b + (n : ℤ) ≤ c →
      ⌈d.time (b + (n : ℤ) - 1) - t⌉₊ = n := by
    intro n
    induction n with
    | zero => intro _; simpa using Nat.ceil_eq_zero.mpr (sub_nonpos.mpr hPast)
    | succ n ih =>
      intro hn
      have hn' : b + (n : ℤ) ≤ c := by omega
      have hA : a.time (b + (n : ℤ)) ≤ t := by
        apply le_of_not_gt
        intro h
        have := (timeCut_spec a t _).mp h
        change c ≤ b + (n : ℤ) at this
        omega
      have hD : t < d.time (b + (n : ℤ)) :=
        (timeCut_spec d t _).mpr (by dsimp [b]; omega)
      have hStep := hRec (b + (n : ℤ) - 1)
      rw [show b + (n : ℤ) - 1 + 1 = b + (n : ℤ) by omega] at hStep
      have hIndex : b + ((n + 1 : ℕ) : ℤ) - 1 = b + (n : ℤ) := by omega
      rw [hIndex]
      cases n with
      | zero =>
        have hLe : d.time b ≤ t + 1 := by
          simp only [Nat.cast_zero, add_zero] at hA hStep
          rw [hStep]
          linarith [max_le hA hPast]
        have hPos : 0 < ⌈d.time b - t⌉₊ := Nat.ceil_pos.mpr (by simpa using sub_pos.mpr hD)
        have hCeil : ⌈d.time b - t⌉₊ ≤ 1 := Nat.ceil_le.mpr (by norm_num; linarith)
        simpa using (show ⌈d.time b - t⌉₊ = 1 by omega)
      | succ n =>
        have hPrev : t < d.time (b + ((n + 1 : ℕ) : ℤ) - 1) :=
          (timeCut_spec d t _).mpr (by dsimp [b]; omega)
        rw [hStep, max_eq_right (hA.trans hPrev.le)]
        rw [show d.time (b + ((n + 1 : ℕ) : ℤ) - 1) + 1 - t =
          (d.time (b + ((n + 1 : ℕ) : ℤ) - 1) - t) + 1 by ring]
        rw [Nat.ceil_add_one (sub_nonneg.mpr hPrev.le), ih hn']
  have hN : b + (((c - b).toNat : ℕ) : ℤ) = c := by omega
  have hc := hCount (c - b).toNat (by omega)
  rw [hN] at hc
  rw [population_at_cut, FifoPopulationAccounting.countOfWork,
    bilateralWorkload_at_cut a d.time d.ordered t, FifoPopulationAccounting.ceil_ofReal]
  exact_mod_cast hc.symm
/-- Actual packet lifetimes, retaining each FIFO arrival label. -/
def packets (a d : ℤ → ℝ) (i : ℤ) : Unit ⊕ LittleLaw.PacketMark :=
  Sum.inr (a i, (d i - a i).toNNReal)

theorem packet_population (a d : ℤ → ℝ) (hRelease : ∀ i, a i ≤ d i) (t : ℝ) :
    LittleLaw.packetSum (LittleLaw.presentAt t) (packets a d) = population a d t := by
  apply tsum_congr
  intro i
  have hDuration : ((d i - a i).toNNReal : ℝ) = d i - a i := Real.coe_toNNReal _ (sub_nonneg.mpr (hRelease i))
  simp only [packets, Sum.elim_inr, LittleLaw.presentAt, hDuration,
    add_sub_cancel, Set.indicator_apply, Set.mem_Ico]

/-- The workload-derived count is the count of actual packet lifetime
intervals, rather than an arbitrary stationary observable. -/
theorem packet_population_eq_workload (a d : Stream) (hRelease : ∀ i, a.time i + 1 ≤ d.time i)
    (hRec : ∀ i, d.time (i + 1) = max (a.time (i + 1)) (d.time i) + 1) (t : ℝ) :
    LittleLaw.packetSum (LittleLaw.presentAt t) (packets a.time d.time) =
      FifoPopulationAccounting.countOfWork (bilateralWorkload a.time d.time t) :=
  (packet_population a.time d.time (fun i => by linarith [hRelease i]) t).trans
    (population_eq_ceil a d hRelease hRec t)

/-- Unit service turns finite mean population into finite expected
arrival counts, without assuming Poisson arrivals at downstream queues. -/
theorem arrival_window_le (a d : ℤ → ℝ) (hRelease : ∀ i, a i + 1 ≤ d i) (t : ℝ) :
    (∑' i : ℤ, if t < a i ∧ a i ≤ t + 1 then (1 : ENNReal) else 0) ≤ population a d (t + 1) := by
  apply tsum_le_tsum
  intro i
  dsimp only
  split_ifs with hi hj
  · exact le_rfl
  · exfalso
    apply hj
    exact ⟨hi.2, by linarith [hRelease i, hi.1]⟩
  · exact zero_le
  · exact le_rfl

theorem departure_window_le (a d : ℤ → ℝ) (hRelease : ∀ i, a i + 1 ≤ d i) (t : ℝ) :
    (∑' i : ℤ, if t < d i ∧ d i ≤ t + 1 then (1 : ENNReal) else 0) ≤ population a d t := by
  apply tsum_le_tsum
  intro i
  dsimp only
  split_ifs with hi hj
  · exact le_rfl
  · exfalso
    apply hj
    exact ⟨by linarith [hRelease i, hi.2], hi.1⟩
  · exact zero_le
  · exact le_rfl
end ButterflyQueues.BilateralFifoPopulation