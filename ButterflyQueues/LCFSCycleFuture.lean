module
public import ButterflyQueues.PacketFuture

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSCycleFuture
open LCFSConcreteCycles LCFSCycleRootSampling LCFSSourceRegeneration PacketFuture

theorem busyStart_succ (data : Base) (i : ℤ) :
    busyStart data (i + 1) = busyStart data i + ((data.1 i).1 : ℝ) + (data.2 i : ℝ) := by
  change BilateralRenewal.anchor (LCFSCycles.gaps (skeleton data)) (i + 1) +
      (data.2 (i + 1 - 1) : ℝ) / 2 =
    (BilateralRenewal.anchor (LCFSCycles.gaps (skeleton data)) i + (data.2 (i - 1) : ℝ) / 2) +
      ((data.1 i).1 : ℝ) + (data.2 i : ℝ)
  rw [BilateralRenewal.anchor_succ]
  simp only [LCFSCycles.gaps, skeleton, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_natCast, add_sub_cancel_right]
  ring

theorem busyStart_monotone (data : Base) : Monotone (busyStart data) := by
  apply monotone_int_of_le_succ
  intro i
  rw [busyStart_succ]
  have hCount : (0 : ℝ) ≤ (data.1 i).1 := Nat.cast_nonneg _
  have hIdle : (0 : ℝ) ≤ data.2 i := NNReal.coe_nonneg _
  linarith

theorem next_root_epoch (data : Base) (n : ℕ) :
    busyStart data ((n : ℤ) + 1) = busyStart data 1 + blockEpoch (futureBlocks data) n := by
  induction n with
  | zero => simp [blockEpoch]
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 1 by omega, busyStart_succ, ih, blockEpoch]
    change busyStart data 1 + blockEpoch (futureBlocks data) n +
        ((data.1 ((n : ℤ) + 1)).1 : ℝ) + (data.2 ((n : ℤ) + 1) : ℝ) = _
    unfold futureBlocks arrayFuture IIDArrayPair.zip
    ring

/-- After the next busy root, the stationary cycle observation's future
packets are exactly the path assembled from its fresh future blocks. -/
theorem cut_observe_next_root (data : Base)
    (hTrace : ∀ i, LCFSTraceSupport.Supported (data.1 i) ∧ IsFiniteMeasure (data.1 i).2)
    (hIdle : ∀ i, 0 < (data.2 i : ℝ)) (t : ℝ) (ht : 0 ≤ t) :
    cut (observe (data, busyStart data 1 + t)) = view (futureBlocks data, t) := by
  unfold observe cut
  rw [Measure.restrict_sum _ measurableSet_futureSet]
  rw [sum_int_of_nonpositive_zero _ (fun i hi => ?_)]
  · unfold view cut
    rw [Measure.restrict_sum _ measurableSet_futureSet]
    apply congrArg Measure.sum
    funext n
    change cut (LCFSTraceTransform.shift
      (busyStart data ((n : ℤ) + 1) - (busyStart data 1 + t), (data.1 ((n : ℤ) + 1)).2)) = _
    rw [next_root_epoch]
    have hOffset : busyStart data 1 + blockEpoch (futureBlocks data) n -
        (busyStart data 1 + t) = blockEpoch (futureBlocks data) n - t := by ring
    rw [hOffset]
    rfl
  · have := (hTrace i).2
    apply cut_shift_eq_zero _ (hTrace i).1
    have hNext := busyStart_monotone data (show i + 1 ≤ (1 : ℤ) by omega)
    rw [busyStart_succ] at hNext
    have hPositive := hIdle i
    linarith

theorem ae_base_trace_and_idle {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ data ∂baseLaw rate,
      (∀ i, LCFSTraceSupport.Supported (data.1 i) ∧ IsFiniteMeasure (data.1 i).2) ∧
      ∀ i, 0 < (data.2 i : ℝ) := by
  have hTrace : ∀ᵐ data ∂baseLaw rate,
      ∀ i, LCFSTraceSupport.Supported (data.1 i) ∧ IsFiniteMeasure (data.1 i).2 := by
    apply ae_all_iff.mpr
    intro i
    exact (busy_preserving hr i).quasiMeasurePreserving.ae
      ((LCFSTraceSupport.concreteLaw_supported hr hRate).and
        (LCFSTraceCovariance.concreteLaw_finite (rate : ℝ)))
  have hIdle : ∀ᵐ data ∂baseLaw rate, ∀ i, 0 < (data.2 i : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (EquilibriumExponential.gaps_ae_positive hr)
  exact hTrace.and hIdle

theorem ae_sample_trace_and_idle {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂sampleLaw rate,
      (∀ i, LCFSTraceSupport.Supported (pair.1.1 i) ∧ IsFiniteMeasure (pair.1.1 i).2) ∧
      ∀ i, 0 < (pair.1.2 i : ℝ) := by
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := baseLaw rate) (ν := (volume : Measure ℝ))).ae (ae_base_trace_and_idle hr hRate)
  exact Measure.ae_smul_measure (ae_restrict_of_ae hProduct (s := CycleReversal.interior roof)) _

def rootTime (pair : Base × ℝ) : ℝ := busyStart pair.1 1 - pair.2

theorem measurable_rootTime : Measurable rootTime :=
  ((measurable_busyStart 1).comp measurable_fst).sub measurable_snd

def observedFuture (pair : (Base × ℝ) × ℝ) : Measure (ℝ × ℝ) :=
  cut (observe (pair.1.1, pair.1.2 + pair.2))

theorem measurable_observedFuture : Measurable observedFuture :=
  measurable_cut.comp (measurable_observe.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)))

/-- This is the almost-sure path match required by the bounded-occupation
stationary sampling theorem, for the concrete reversible cycle process. -/
theorem ae_root_future_match {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂sampleLaw rate, ∀ t, 0 ≤ t →
      observedFuture (pair, t + rootTime pair) = view (futureBlocks pair.1, t) := by
  filter_upwards [ae_sample_trace_and_idle hr hRate] with pair hp
  intro t ht
  unfold observedFuture rootTime
  have hTime : pair.2 + (t + (busyStart pair.1 1 - pair.2)) = busyStart pair.1 1 + t := by ring
  rw [hTime]
  exact cut_observe_next_root pair.1 hp.1 hp.2 t ht
end ButterflyQueues.LCFSCycleFuture
