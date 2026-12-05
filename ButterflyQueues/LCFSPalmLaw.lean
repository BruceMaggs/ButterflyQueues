module
public import ButterflyQueues.RenewalPalmOccupation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSPalmLaw
open BilateralRenewal LCFSSourcePaths LCFSStationaryPackets MarkedCampbell

def duration (gaps : Gaps) (i : ℤ) : ℝ≥0 := (busyCount (anchor gaps) i : ℝ≥0)

theorem measurable_duration (i : ℤ) : Measurable (fun gaps => duration gaps i) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ≥0))).comp
    ((measurable_busyCount i).comp (measurable_pi_iff.mpr measurable_anchor))

theorem duration_rebase (gaps : Gaps) (i : ℤ) : duration gaps i = duration (LCFSRebase.rebase gaps i) 0 := by
  unfold duration
  rw [LCFSRebase.anchor_eq, busyCount_translate, busyCount_relabel, zero_add]

theorem packets_eq (pair : Gaps × ℝ) (i : ℤ) :
    packets pair i = Sum.inr (anchor pair.1 i - pair.2, duration pair.1 i) := by
  unfold packets markify
  have hd : departure (anchor pair.1) i - pair.2 - (anchor pair.1 i - pair.2) = (duration pair.1 i : ℝ) := by
    unfold departure duration
    simp only [NNReal.coe_natCast]
    ring
  rw [hd, Real.toNNReal_coe]

theorem marked_count (pair : Gaps × ℝ) (B : Set ℝ≥0) (hB : MeasurableSet B) :
    countingMeasure (packets pair) (Ioc (0 : ℝ) 1 ×ˢ B) =
      ∑' i : ℤ, RenewalPalmOccupation.contribution
        (fun gaps i => B.indicator (fun _ => (1 : ℝ≥0∞)) (duration gaps i)) i pair := by
  classical
  rw [countingMeasure, Measure.sum_apply _ (measurableSet_Ioc.prod hB)]
  apply tsum_congr
  intro i
  rw [packets_eq]
  unfold eventMeasure
  simp only [Sum.elim_inr]
  rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod hB)]
  unfold RenewalPalmOccupation.contribution
  by_cases ha : anchor pair.1 i - pair.2 ∈ Ioc (0 : ℝ) 1 <;>
    by_cases hb : duration pair.1 i ∈ B <;> simp [ha, hb]

/-- The actual stationary unit-window duration measure equals the
Poisson rate times the ordinary arrival-rooted duration law. -/
theorem unitMarks_eq {rate : ℝ≥0} (hr : 0 < rate) :
    unitMarks (process rate hr).intensity =
      (rate : ℝ≥0∞) • (EquilibriumExponential.gapProcessLaw rate).map (fun gaps => duration gaps 0) := by
  apply Measure.ext
  intro B hB
  rw [unitMarks_apply _ _ hB, smul_apply, smul_eq_mul]
  change ((PoissonOriginCalibration.samplingLaw rate).bind (fun pair => countingMeasure (packets pair))) (Ioc 0 1 ×ˢ B) = _
  rw [Measure.bind_apply (measurableSet_Ioc.prod hB) measurable_counts.aemeasurable]
  simp_rw [marked_count _ B hB]
  have hf (i : ℤ) : Measurable (fun gaps : Gaps => B.indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) (duration gaps i)) :=
    (measurable_const.indicator hB).comp (measurable_duration i)
  rw [RenewalPalmOccupation.root_formula hr _ hf (fun gaps i => by rw [duration_rebase])]
  congr 1
  rw [Measure.map_apply (measurable_duration 0) hB]
  have he : (fun gaps => B.indicator (fun _ => (1 : ℝ≥0∞)) (duration gaps 0)) =
      ((fun gaps => duration gaps 0) ⁻¹' B).indicator (fun _ => 1) := by
    funext gaps
    by_cases hb : duration gaps 0 ∈ B <;> simp [hb]
  rw [he, lintegral_indicator (hB.preimage (measurable_duration 0))]
  simp

/-- Identification of the constructed stationary Palm law with the
original independent-exponential-gap arrival-rooted LCFS lifetime law. -/
theorem palmDuration_eq {rate : ℝ≥0} (hr : 0 < rate) :
    (process rate hr).palmDuration =
      (EquilibriumExponential.gapProcessLaw rate).map (fun gaps => duration gaps 0) := by
  classical
  have hz : (rate : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hr
  rw [StationaryPackets.palmDuration, rate_eq, ite_eq_right hz, unitMarks_eq hr,
    smul_smul, ENNReal.inv_mul_cancel hz ENNReal.coe_ne_top, one_smul]

/-- Exact stationary arrival-average LCFS-PR delay, with the Palm law
identified rather than assumed. -/
theorem meanDelay_eq {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (process rate hr).meanDelay = ENNReal.ofReal (1 / (1 - (rate : ℝ))) := by
  change (∫⁻ d : ℝ≥0, (d : ℝ≥0∞) ∂(process rate hr).palmDuration) = _
  rw [palmDuration_eq hr, lintegral_map measurable_coe_nnreal_ennreal (measurable_duration 0)]
  have hm := ofReal_integral_eq_lintegral_ofReal (LCFSArrivalMean.lifetime_integrable hr hRate)
    (Filter.Eventually.of_forall (fun gaps => Nat.cast_nonneg (busyCount (anchor gaps) 0)))
  rw [LCFSArrivalMean.lifetime_mean hr hRate] at hm
  simpa only [LCFSArrivalMean.lifetime, duration, ENNReal.ofReal_natCast, ENNReal.coe_natCast] using hm.symm

theorem occupation_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫⁻ pair, LittleLaw.packetSum LittleLaw.presentAtZero (packets pair) ∂PoissonOriginCalibration.samplingLaw rate) =
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  rw [marked_little_law rate hr, meanDelay_eq hr hRate,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg rate)]
  congr 1
  ring
end ButterflyQueues.LCFSPalmLaw
