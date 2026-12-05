module
public import ButterflyQueues.LCFSCycleRootSampling
public import ButterflyQueues.LCFSTraceSupport

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PacketFuture
open LCFSAssemblyPermutation LCFSTraceSupport LCFSBusyRegeneration LCFSSourceRegeneration

def futureSet : Set (ℝ × ℝ) := {point | 0 ≤ point.1}

theorem measurableSet_futureSet : MeasurableSet futureSet :=
  measurableSet_le measurable_const measurable_fst

def cut (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) := μ.restrict futureSet

theorem measurable_cut : Measurable cut := by
  apply Measure.measurable_of_measurable_coe
  intro events hEvents
  simpa only [cut, Measure.restrict_apply hEvents] using
    Measure.measurable_coe (hEvents.inter measurableSet_futureSet)

def positiveEquiv : ℕ ≃ {i : ℤ // 0 < i} where
  toFun n := ⟨(n : ℤ) + 1, by omega⟩
  invFun i := (i.val - 1).toNat
  left_inv n := by dsimp; omega
  right_inv i := by apply Subtype.ext; dsimp; omega

theorem sum_int_of_nonpositive_zero {E : Type*} [MeasurableSpace E]
    (μ : ℤ → Measure E) (hZero : ∀ i, i ≤ 0 → μ i = 0) :
    Measure.sum μ = Measure.sum (fun n : ℕ => μ ((n : ℤ) + 1)) := by
  rw [← Measure.sum_add_sum_compl {i : ℤ | 0 < i} μ]
  have hNeg : (Measure.sum fun i : ↥({i : ℤ | 0 < i}ᶜ) => μ i) = 0 := by
    apply Measure.sum_eq_zero.mpr
    intro i
    apply hZero
    have hi := i.property
    change ¬ 0 < i.val at hi
    omega
  rw [hNeg, add_zero]
  exact (Measure.sum_comp_equiv positiveEquiv (fun i : {i : ℤ // 0 < i} => μ i)).symm

/-- A complete earlier busy trace contributes no future-born packets
when the observation time is strictly beyond that busy period's end. -/
theorem cut_shift_eq_zero (value : Trace) [IsFiniteMeasure value.2]
    (hSupport : Supported value) (start time : ℝ) (hPast : start + (value.1 : ℝ) < time) :
    cut (LCFSTraceTransform.shift (start - time, value.2)) = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [cut, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, LCFSTraceTransform.shift_eq,
    Measure.map_apply ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))
      measurableSet_futureSet]
  apply le_antisymm _ bot_le
  calc
    value.2 ((fun point : ℝ × ℝ => (point.1 + (start - time), point.2 + (start - time))) ⁻¹'
        futureSet) ≤ value.2 (outside value.1) := by
      apply measure_mono
      intro point hp
      change 0 ≤ point.1 + (start - time) at hp
      change ¬ (0 ≤ point.1 ∧ point.1 < point.2 ∧ point.2 ≤ (value.1 : ℝ))
      intro hInside
      have := hInside.2.1
      have := hInside.2.2
      linarith
    _ = 0 := hSupport

/-- The future packet path seen t time units after a busy root. -/
def view (pair : (ℕ → Block) × ℝ) : Measure (ℝ × ℝ) :=
  cut (Measure.sum (fun i => LCFSTraceTransform.shift
    (blockEpoch pair.1 i - pair.2, (pair.1 i).1.2)))

theorem measurable_view : Measurable view := by
  apply measurable_cut.comp
  apply FiniteCounting.measurable_sum
  intro i
  exact LCFSTraceTransform.measurable_shift.comp
    ((((measurable_blockEpoch i).comp measurable_fst).sub measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst).fst.snd)

/-- The explicit measurable future view agrees with translating the full
assembled packet measure and then discarding packets born before zero. -/
theorem view_eq_moveOrigin (blocks : ℕ → Block) (t : ℝ) :
    view (blocks, t) = cut (LCFSCycles.moveOrigin t (futurePackets blocks)) := by
  unfold view LCFSCycles.moveOrigin futurePackets
  apply congrArg cut
  rw [Measure.map_sum (LCFSCycles.measurable_moveEvent t).aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [LCFSConcreteCycles.shift_eq_cut, LCFSConcreteCycles.shift_eq_cut,
    Measure.map_map (LCFSCycles.measurable_moveEvent t)
      ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))]
  congr 1
  funext point
  ext <;> simp only [Function.comp_apply, LCFSCycles.moveEvent] <;> ring
end ButterflyQueues.PacketFuture
