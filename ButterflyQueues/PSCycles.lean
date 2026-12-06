module
public import ButterflyQueues.PSBusyMoment
public import ButterflyQueues.LCFSCycleSampling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.PSCycles
open LCFSAssemblyPermutation LCFSTraceTransform LCFSTraceCovariance

abbrev Base := (ℤ → Trace) × (ℤ → ℝ≥0)

def baseLaw (rate : ℝ≥0) : Measure Base :=
  (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate)).prod (EquilibriumExponential.gapProcessLaw rate)

theorem baseLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) : IsProbabilityMeasure (baseLaw rate) := by
  have := PSBusyTrace.law_probability hr hRate
  have := EquilibriumExponential.gapProcess_probability hr
  unfold baseLaw
  infer_instance

def reverseBase (data : Base) : Base :=
  ((fun i => LCFSTraceTransform.reverse (data.1 (-i))), fun i => data.2 (-i - 1))

def shiftBase (data : Base) : Base := ((fun i => data.1 (i + 1)), fun i => data.2 (i + 1))

theorem reverseBase_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving reverseBase (baseLaw rate) (baseLaw rate) := by
  have := PSBusyTrace.law_probability hr hRate
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  have hIndex : MeasurePreserving (fun array : ℤ → Trace => fun i => array (-i))
      (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate))
      (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate)) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (-i)),
      Measure.map_infinitePi_infinitePi_of_inj neg_injective⟩
  have hReflect : MeasurePreserving (fun array : ℤ → Trace => fun i => LCFSTraceTransform.reverse (array i))
      (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate))
      (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate)) := by
    refine ⟨measurable_pi_iff.mpr (fun i => measurable_reverse.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_reverse)]
    simp_rw [(PSBusyTrace.reverse_preserving rate).map_eq]
  have hIdle : MeasurePreserving (fun array : ℤ → ℝ≥0 => fun i => array (-i - 1))
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.gapProcessLaw rate) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (-i - 1)),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j hij => by omega)⟩
  exact (hReflect.comp hIndex).prod hIdle

theorem shiftBase_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving shiftBase (baseLaw rate) (baseLaw rate) := by
  have := PSBusyTrace.law_probability hr hRate
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  have hBusy : MeasurePreserving (fun array : ℤ → Trace => fun i => array (i + 1))
      (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate))
      (Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate)) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1)),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j hij => by omega)⟩
  have hIdle : MeasurePreserving (fun array : ℤ → ℝ≥0 => fun i => array (i + 1))
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.gapProcessLaw rate) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1)),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j hij => by omega)⟩
  exact hBusy.prod hIdle

/-- Reuse only the cycle-clock geometry, forgetting packet records. No
synthetic busy-period law is used by this projection. -/
def skeleton (data : Base) : LCFSCycles.Base :=
  ((fun i => ((data.1 i).1, [])), data.2)

theorem measurable_skeleton : Measurable skeleton :=
  (measurable_pi_iff.mpr (fun i => (((measurable_pi_apply i).comp measurable_fst).fst.prodMk
    measurable_const))).prodMk measurable_snd

def roof (data : Base) : ℝ := LCFSCycles.roof (skeleton data)
def busyStart (data : Base) (i : ℤ) : ℝ := LCFSCycles.busyStart (skeleton data) i

theorem measurable_roof : Measurable roof := LCFSCycles.measurable_roof.comp measurable_skeleton
theorem measurable_busyStart (i : ℤ) : Measurable (fun data => busyStart data i) :=
  (LCFSCycles.measurable_busyStart i).comp measurable_skeleton

theorem skeleton_reverse (data : Base) : skeleton (reverseBase data) = LCFSCycles.reverseBase (skeleton data) := rfl
theorem skeleton_shift (data : Base) : skeleton (shiftBase data) = LCFSCycles.shiftBase (skeleton data) := rfl

theorem roof_reverse (data : Base) : roof (reverseBase data) = roof data := by
  rw [roof, skeleton_reverse, LCFSCycles.roof_reverse]
  rfl

theorem busyStart_reverse (data : Base) (i : ℤ) :
    busyStart (reverseBase data) i = roof data - busyStart data (-i) - ((data.1 (-i)).1 : ℝ) := by
  exact LCFSCycles.busyStart_reverse (skeleton data) i

theorem busyStart_shift (data : Base) (i : ℤ) :
    busyStart (shiftBase data) i = busyStart data (i + 1) - roof data :=
  LCFSCycles.busyStart_shift (skeleton data) i

def cycleMeasure (pair : Base × ℝ) (i : ℤ) : Measure Point :=
  shift (busyStart pair.1 i - pair.2, (pair.1.1 i).2)

def observe (pair : Base × ℝ) : Measure Point := Measure.sum (fun i : ℤ => cycleMeasure pair i)

theorem measurable_cycleMeasure (i : ℤ) : Measurable (fun pair : Base × ℝ => cycleMeasure pair i) :=
  measurable_shift.comp ((((measurable_busyStart i).comp measurable_fst).sub measurable_snd).prodMk
    (((measurable_pi_apply i).comp measurable_fst.fst).snd))

theorem measurable_observe : Measurable observe := FiniteCounting.measurable_sum _ measurable_cycleMeasure

theorem shift_eq_cut (t : ℝ) (μ : Measure Point) :
    shift (t, μ) = (cut μ).map (fun point => (point.1 + t, point.2 + t)) := by
  have := cut_finite μ
  change ((Measure.dirac t).prod (cut μ)).map shiftPoint = _
  rw [Measure.dirac_prod, Measure.map_map measurable_shiftPoint measurable_prodMk_left]
  rfl

theorem mirror_eq_cut (t : ℝ) (μ : Measure Point) :
    mirror (t, μ) = (cut μ).map (fun point => (t - point.2, t - point.1)) := by
  have := cut_finite μ
  change ((Measure.dirac t).prod (cut μ)).map mirrorPoint = _
  rw [Measure.dirac_prod, Measure.map_map measurable_mirrorPoint measurable_prodMk_left]
  rfl

theorem cycleMeasure_phase (data : Base) (t h : ℝ) (i : ℤ) :
    cycleMeasure (data, t + h) i = (cycleMeasure (data, t) i).map (LCFSCycles.moveEvent h) := by
  rw [cycleMeasure, cycleMeasure, shift_eq_cut, shift_eq_cut,
    Measure.map_map (LCFSCycles.measurable_moveEvent h)
      ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))]
  congr 1
  funext point
  ext <;> simp only [LCFSCycles.moveEvent, Function.comp_apply] <;> ring

theorem observe_phase (data : Base) (t h : ℝ) :
    observe (data, t + h) = LCFSCycles.moveOrigin h (observe (data, t)) := by
  rw [observe, LCFSCycles.moveOrigin, observe, Measure.map_sum (LCFSCycles.measurable_moveEvent h).aemeasurable]
  exact congrArg Measure.sum (funext (fun i => cycleMeasure_phase data t h i))

theorem observe_cycle (data : Base) (t : ℝ) :
    observe (data, t + roof data) = observe (shiftBase data, t) := by
  have hEach (i : ℤ) : cycleMeasure (shiftBase data, t) i = cycleMeasure (data, t + roof data) (i + 1) := by
    unfold cycleMeasure
    rw [busyStart_shift]
    have hOffset : busyStart data (i + 1) - roof data - t = busyStart data (i + 1) - (t + roof data) := by ring
    rw [hOffset]
    rfl
  symm
  rw [observe]
  simp_rw [hEach]
  exact Measure.sum_comp_equiv (Equiv.addRight (1 : ℤ)) (fun i => cycleMeasure (data, t + roof data) i)

theorem cycleMeasure_reverse (data : Base) (t : ℝ) (i : ℤ) :
    cycleMeasure (reverseBase data, roof data - t) i =
      (cycleMeasure (data, t) (-i)).map LCFSCycles.reverseEvent := by
  unfold cycleMeasure
  rw [busyStart_reverse]
  change shift (roof data - busyStart data (-i) - ((data.1 (-i)).1 : ℝ) - (roof data - t),
    mirror (((data.1 (-i)).1 : ℝ), (data.1 (-i)).2)) = _
  have hMirror : Measurable (fun point : Point =>
      (((data.1 (-i)).1 : ℝ) - point.2, ((data.1 (-i)).1 : ℝ) - point.1)) :=
    (measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst)
  rw [shift_eq, mirror_eq_cut, shift_eq_cut,
    Measure.map_map ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))
      hMirror,
    Measure.map_map LCFSCycles.measurable_reverseEvent
      ((measurable_fst.add_const _).prodMk (measurable_snd.add_const _))]
  congr 1
  funext point
  ext <;> simp only [LCFSCycles.reverseEvent, Function.comp_apply] <;> ring

theorem observe_reverse (pair : Base × ℝ) :
    observe (CycleReversal.reverse reverseBase roof pair) = LCFSCycles.reversePath (observe pair) := by
  rcases pair with ⟨data, t⟩
  rw [observe, LCFSCycles.reversePath, observe, Measure.map_sum LCFSCycles.measurable_reverseEvent.aemeasurable]
  simp_rw [CycleReversal.reverse, cycleMeasure_reverse]
  exact Measure.sum_comp_equiv (⟨fun i : ℤ => -i, fun i => -i, neg_neg, neg_neg⟩ : ℤ ≃ ℤ)
    (fun i => (cycleMeasure (data, t) i).map LCFSCycles.reverseEvent)

theorem busy_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (i : ℤ) :
    MeasurePreserving (fun data : Base => data.1 i) (baseLaw rate) (PSBusyTrace.law rate) := by
  have := PSBusyTrace.law_probability hr hRate
  have := EquilibriumExponential.gapProcess_probability hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => PSBusyTrace.law rate) i).comp measurePreserving_fst

theorem idle_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (i : ℤ) :
    MeasurePreserving (fun data : Base => data.2 i) (baseLaw rate) (EquilibriumExponential.gapMeasure rate) := by
  have := PSBusyTrace.law_probability hr hRate
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => EquilibriumExponential.gapMeasure rate) i).comp
    (measurePreserving_snd (μ := Measure.infinitePi (fun _ : ℤ => PSBusyTrace.law rate)))

theorem roof_formula (data : Base) :
    roof data = (data.2 (-1) : ℝ) / 2 + (data.2 0 : ℝ) / 2 + ((data.1 0).1 : ℝ) := by
  simp only [roof, LCFSCycles.roof, LCFSCycles.gaps, skeleton, zero_sub,
    NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]
  ring

theorem roof_nonneg (data : Base) : 0 ≤ roof data := by
  change (0 : ℝ) ≤ (LCFSCycles.gaps (skeleton data) 0 : ℝ)
  exact NNReal.coe_nonneg _

theorem roof_integrable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable roof (baseLaw rate) := by
  have hIdle (i : ℤ) : Integrable (fun data : Base => (data.2 i : ℝ)) (baseLaw rate) :=
    (idle_preserving hr hRate i).integrable_comp_of_integrable
    (EquilibriumExponential.gapMeasure_integrable hr)
  have hBusy : Integrable (fun data : Base => ((data.1 0).1 : ℝ)) (baseLaw rate) :=
    (busy_preserving hr hRate 0).integrable_comp_of_integrable
    (PSBusyMoment.count_integrable hr hRate)
  exact (((hIdle (-1)).div_const 2).add ((hIdle 0).div_const 2)).add hBusy |>.congr
    (Filter.Eventually.of_forall (fun data => (roof_formula data).symm))

theorem roof_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ data : Base, roof data ∂baseLaw rate) = (rate : ℝ)⁻¹ + 1 / (1 - (rate : ℝ)) := by
  have hIdle (i : ℤ) : Integrable (fun data : Base => (data.2 i : ℝ)) (baseLaw rate) :=
    (idle_preserving hr hRate i).integrable_comp_of_integrable
    (EquilibriumExponential.gapMeasure_integrable hr)
  have hBusy : Integrable (fun data : Base => ((data.1 0).1 : ℝ)) (baseLaw rate) :=
    (busy_preserving hr hRate 0).integrable_comp_of_integrable
    (PSBusyMoment.count_integrable hr hRate)
  have hIdleMean (i : ℤ) : (∫ data : Base, (data.2 i : ℝ) ∂baseLaw rate) = (rate : ℝ)⁻¹ :=
    (LCFSBusyMean.integral_of_preserving (idle_preserving hr hRate i) measurable_coe_nnreal_real).trans
      (EquilibriumExponential.gapMeasure_mean hr)
  have hBusyMean : (∫ data : Base, ((data.1 0).1 : ℝ) ∂baseLaw rate) = 1 / (1 - (rate : ℝ)) :=
    (LCFSBusyMean.integral_of_preserving (busy_preserving hr hRate 0)
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst)).trans
        (PSBusyMoment.count_mean hr hRate)
  have hRoof : roof = fun data : Base => (data.2 (-1) : ℝ) / 2 + (data.2 0 : ℝ) / 2 + ((data.1 0).1 : ℝ) :=
    funext roof_formula
  have hIdleSum : Integrable (fun data : Base => (data.2 (-1) : ℝ) / 2 + (data.2 0 : ℝ) / 2)
      (baseLaw rate) := ((hIdle (-1)).div_const 2).add ((hIdle 0).div_const 2)
  rw [hRoof, integral_add hIdleSum hBusy,
    integral_add ((hIdle (-1)).div_const 2) ((hIdle 0).div_const 2), integral_div, integral_div,
    hIdleMean, hIdleMean, hBusyMean]
  ring

theorem roof_mean_positive {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    0 < ∫ data : Base, roof data ∂baseLaw rate := by
  rw [roof_mean hr hRate]
  have h0 : (0 : ℝ) < rate := hr
  positivity

def frequency (rate : ℝ≥0) : ℝ≥0 := Real.toNNReal ((∫ data : Base, roof data ∂baseLaw rate)⁻¹)
def sampleLaw (rate : ℝ≥0) : Measure (Base × ℝ) := CycleReversal.law (baseLaw rate) roof (frequency rate)
def pathLaw (rate : ℝ≥0) : Measure (Measure Point) := (sampleLaw rate).map observe

theorem sampleLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (sampleLaw rate) := by
  have := baseLaw_probability hr hRate
  apply CycleReversal.law_probability _ _ measurable_roof
  change ENNReal.ofReal ((∫ data : Base, roof data ∂baseLaw rate)⁻¹) * _ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (roof_integrable hr hRate)
    (Filter.Eventually.of_forall roof_nonneg),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (roof_mean_positive hr hRate).le),
    inv_mul_cancel₀ (ne_of_gt (roof_mean_positive hr hRate)), ENNReal.ofReal_one]

theorem pathLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (pathLaw rate) := by
  have := sampleLaw_probability hr hRate
  unfold pathLaw
  infer_instance

/-- Stationarity of the equilibrium cycle construction using the actual
source busy-period law. Identification with the original two-sided source
path construction is a separate required theorem. -/
theorem pathLaw_stationary {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (h : ℝ) :
    MeasurePreserving (LCFSCycles.moveOrigin h) (pathLaw rate) (pathLaw rate) := by
  have := baseLaw_probability hr hRate
  refine ⟨LCFSCycles.measurable_moveOrigin h, ?_⟩
  unfold pathLaw sampleLaw
  rw [CycleReversal.observable_law_eq_cycle _ _ measurable_roof _ _ measurable_observe]
  exact CycleStationarity.law_stationary (baseLaw rate) roof measurable_roof roof_nonneg
    shiftBase (shiftBase_preserving hr hRate) observe measurable_observe
    LCFSCycles.moveOrigin LCFSCycles.measurable_moveOrigin LCFSCycles.moveOrigin_inverse
    observe_phase observe_cycle (frequency rate) h

/-- Reversal of the full equilibrium cycle path law. Busy traces are
drawn from the proved source law, with the correct length-biased phase. -/
theorem pathLaw_reverse_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving LCFSCycles.reversePath (pathLaw rate) (pathLaw rate) := by
  have := baseLaw_probability hr hRate
  exact CycleReversal.observable_reverse_preserving (baseLaw rate) reverseBase (reverseBase_preserving hr hRate)
    roof measurable_roof roof_reverse (frequency rate) observe measurable_observe
    LCFSCycles.reversePath LCFSCycles.measurable_reversePath observe_reverse

theorem frequency_coe {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (frequency rate : ℝ) = (rate : ℝ) * (1 - (rate : ℝ)) := by
  rw [frequency, Real.coe_toNNReal _ (inv_nonneg.mpr (roof_mean_positive hr hRate).le), roof_mean hr hRate]
  have hr0 : (rate : ℝ) ≠ 0 := ne_of_gt hr
  have hs0 : 1 - (rate : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hRate)
  have hSum : (rate : ℝ)⁻¹ + 1 / (1 - (rate : ℝ)) = ((rate : ℝ) * (1 - (rate : ℝ)))⁻¹ := by
    field_simp
    ring
  rw [hSum, inv_inv]

end ButterflyQueues.PSCycles
