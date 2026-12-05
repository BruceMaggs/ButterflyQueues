module
public import ButterflyQueues.RenewalPalmTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RenewalPalmOccupation
open BilateralRenewal RenewalPalmOverlap

theorem occupation_integral (rate : ℝ≥0) (F : Gaps × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ pair, F pair ∂PoissonOriginCalibration.samplingLaw rate) =
      (rate : ℝ≥0∞) * ∫⁻ gaps, ∫⁻ t in Ico 0 (roof gaps), F (gaps, t) ∂volume
        ∂EquilibriumExponential.gapProcessLaw rate := by
  have hStrip := CycleStationarity.measurableSet_strip (lower := fun _ : Gaps => 0) measurable_const measurable_roof
  rw [PoissonOriginCalibration.samplingLaw, lintegral_smul_measure]
  congr 1
  rw [← lintegral_indicator hStrip, lintegral_prod _ (hF.indicator hStrip).aemeasurable]
  apply lintegral_congr
  intro gaps
  change (∫⁻ t, (Ioc 0 (roof gaps)).indicator (fun t => F (gaps, t)) t ∂volume) = _
  rw [lintegral_indicator measurableSet_Ioc,
    ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := 0) (b := roof gaps))]

def contribution (f : Gaps → ℤ → ℝ≥0∞) (i : ℤ) (pair : Gaps × ℝ) : ℝ≥0∞ :=
  if anchor pair.1 i - pair.2 ∈ Ioc 0 1 then f pair.1 i else 0

theorem measurable_contribution (f : Gaps → ℤ → ℝ≥0∞) (i : ℤ) (hf : Measurable (fun gaps => f gaps i)) :
    Measurable (contribution f i) :=
  Measurable.ite (measurableSet_Ioc.preimage (((measurable_anchor i).comp measurable_fst).sub measurable_snd))
    (hf.comp measurable_fst) measurable_const

theorem phase_integral (f : Gaps → ℤ → ℝ≥0∞) (gaps : Gaps) (i : ℤ) :
    (∫⁻ t in Ico 0 (roof gaps), contribution f i (gaps, t) ∂volume) = f gaps i * overlap gaps i := by
  have hMem (t : ℝ) : anchor gaps i - t ∈ Ioc (0 : ℝ) 1 ↔ t ∈ Ico (anchor gaps i - 1) (anchor gaps i) := by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold contribution
  simp_rw [hMem]
  have hInd : (fun t : ℝ => if t ∈ Ico (anchor gaps i - 1) (anchor gaps i) then f gaps i else 0) =
      (Ico (anchor gaps i - 1) (anchor gaps i)).indicator (fun _ => f gaps i) := by
    funext t
    by_cases ht : t ∈ Ico (anchor gaps i - 1) (anchor gaps i) <;> simp [ht]
  rw [hInd]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Measure.restrict_apply measurableSet_Ico]
  simp only [overlap, Set.inter_comm, mul_comm]

/-- Turn the actual time-stationary observation-window sum into the
renewal overlap formula. The endpoint convention is handled by Lebesgue
nullity, rather than by excluding tied source events as a hypothesis. -/
theorem occupation_sum (rate : ℝ≥0) (f : Gaps → ℤ → ℝ≥0∞)
    (hf : ∀ i, Measurable (fun gaps => f gaps i)) :
    (∫⁻ pair, ∑' i : ℤ, contribution f i pair ∂PoissonOriginCalibration.samplingLaw rate) =
      (rate : ℝ≥0∞) * ∑' i : ℤ, ∫⁻ gaps, f gaps i * overlap gaps i ∂EquilibriumExponential.gapProcessLaw rate := by
  rw [occupation_integral rate _ (Measurable.tsum (fun i => measurable_contribution f i (hf i)))]
  congr 1
  have hInner (gaps : Gaps) :
      (∫⁻ t in Ico 0 (roof gaps), ∑' i : ℤ, contribution f i (gaps, t) ∂volume) =
        ∑' i : ℤ, f gaps i * overlap gaps i := by
    have hPhase (i : ℤ) : Measurable (fun t : ℝ => contribution f i (gaps, t)) :=
      (measurable_contribution f i (hf i)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_tsum (fun i => (hPhase i).aemeasurable)]
    exact tsum_congr (fun i => phase_integral f gaps i)
  simp_rw [hInner]
  exact lintegral_tsum (fun i => ((hf i).mul (measurable_overlap i)).aemeasurable)

/-- The arrival-rooted marked mean is identified from the actual
stationary source occupation law. No Palm-law hypothesis is supplied. -/
theorem root_formula {rate : ℝ≥0} (hr : 0 < rate) (f : Gaps → ℤ → ℝ≥0∞)
    (hf : ∀ i, Measurable (fun gaps => f gaps i))
    (hCov : ∀ gaps i, f gaps i = f (LCFSRebase.rebase gaps i) 0) :
    (∫⁻ pair, ∑' i : ℤ, contribution f i pair ∂PoissonOriginCalibration.samplingLaw rate) =
      (rate : ℝ≥0∞) * ∫⁻ gaps, f gaps 0 ∂EquilibriumExponential.gapProcessLaw rate := by
  rw [occupation_sum rate f hf, RenewalPalmTransport.sum_integrals hr f hf hCov]
end ButterflyQueues.RenewalPalmOccupation
