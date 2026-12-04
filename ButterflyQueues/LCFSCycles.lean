module
public import ButterflyQueues.LCFSBusyLaw
public import ButterflyQueues.FiniteCounting
public import ButterflyQueues.CycleReversal
public import ButterflyQueues.EquilibriumExponential
public import ButterflyQueues.PoissonDeparture

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace

namespace ButterflyQueues.LCFSCycles

abbrev Base := (ℤ → LCFSBusyLaw.Trace) × (ℤ → ℝ≥0)

noncomputable def baseLaw (rate : ℝ≥0) : Measure Base :=
  (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate)).prod
    (EquilibriumExponential.gapProcessLaw rate)

theorem baseLaw_probability {rate : ℝ≥0} (hr : 0 < rate) : IsProbabilityMeasure (baseLaw rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  unfold baseLaw
  infer_instance

noncomputable def reverseBase (data : Base) : Base :=
  ((fun i => LCFSBusyLaw.reverseTrace (data.1 (-i))), fun i => data.2 (-i - 1))

def shiftBase (data : Base) : Base := ((fun i => data.1 (i + 1)), fun i => data.2 (i + 1))

theorem reverseBase_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving reverseBase (baseLaw rate) (baseLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  have hBusy : MeasurePreserving
      (fun array : ℤ → LCFSBusyLaw.Trace => fun i => LCFSBusyLaw.reverseTrace (array (-i)))
      (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate))
      (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate)) := by
    have hIndex : MeasurePreserving (fun array : ℤ → LCFSBusyLaw.Trace => fun i => array (-i))
        (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate))
        (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate)) :=
      ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (-i)),
        Measure.map_infinitePi_infinitePi_of_inj neg_injective⟩
    have hReflect : MeasurePreserving (fun array : ℤ → LCFSBusyLaw.Trace => fun i => LCFSBusyLaw.reverseTrace (array i))
        (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate))
        (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate)) := by
      refine ⟨measurable_pi_iff.mpr (fun i => LCFSBusyLaw.measurable_reverseTrace.comp (measurable_pi_apply i)), ?_⟩
      rw [Measure.infinitePi_map_pi _ (fun _ => LCFSBusyLaw.measurable_reverseTrace)]
      simp_rw [(LCFSBusyLaw.reverseTrace_preserving rate).map_eq]
    exact hReflect.comp hIndex
  have hIdle : MeasurePreserving (fun array : ℤ → ℝ≥0 => fun i => array (-i - 1))
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.gapProcessLaw rate) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (-i - 1)),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j hij => by omega)⟩
  exact hBusy.prod hIdle

theorem shiftBase_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving shiftBase (baseLaw rate) (baseLaw rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  have hBusy : MeasurePreserving (fun array : ℤ → LCFSBusyLaw.Trace => fun i => array (i + 1))
      (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate))
      (Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate)) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1)),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j hij => by omega)⟩
  have hIdle : MeasurePreserving (fun array : ℤ → ℝ≥0 => fun i => array (i + 1))
      (EquilibriumExponential.gapProcessLaw rate) (EquilibriumExponential.gapProcessLaw rate) :=
    ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + 1)),
      Measure.map_infinitePi_infinitePi_of_inj (fun i j hij => by omega)⟩
  exact hBusy.prod hIdle

/-- Cuts lie at idle-period midpoints. Reversal then preserves the length
of cycle zero exactly, rather than moving the random phase to a neighboring cycle. -/
noncomputable def gaps (data : Base) (i : ℤ) : ℝ≥0 := (data.2 (i - 1) + data.2 i) / 2 + (data.1 i).1

noncomputable def roof (data : Base) : ℝ := (gaps data 0 : ℝ)

noncomputable def busyStart (data : Base) (i : ℤ) : ℝ :=
  BilateralRenewal.anchor (gaps data) i + (data.2 (i - 1) : ℝ) / 2

theorem measurable_gaps (i : ℤ) : Measurable (fun data : Base => gaps data i) := by
  exact (((measurable_pi_apply (i - 1)).comp measurable_snd).add
    ((measurable_pi_apply i).comp measurable_snd)).div_const 2 |>.add
      ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0))).comp
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))

theorem measurable_roof : Measurable roof := measurable_coe_nnreal_real.comp (measurable_gaps 0)

theorem measurable_busyStart (i : ℤ) : Measurable (fun data : Base => busyStart data i) :=
  ((BilateralRenewal.measurable_anchor i).comp (measurable_pi_iff.mpr measurable_gaps)).add
    ((measurable_coe_nnreal_real.comp ((measurable_pi_apply (i - 1)).comp measurable_snd)).div_const 2)

theorem gaps_reverse (data : Base) (i : ℤ) : gaps (reverseBase data) i = gaps data (-i) := by
  unfold gaps reverseBase LCFSBusyLaw.reverseTrace
  simp only
  have hIndex : -(i - 1) - 1 = -i := by omega
  rw [hIndex]
  congr 2
  rw [add_comm]

theorem roof_reverse (data : Base) : roof (reverseBase data) = roof data := by
  unfold roof
  rw [gaps_reverse, neg_zero]

theorem anchor_reverse (gap : BilateralRenewal.Gaps) (i : ℤ) :
    BilateralRenewal.anchor (fun j => gap (-j)) i =
      (gap 0 : ℝ) - BilateralRenewal.anchor gap (1 - i) := by
  symm
  apply BilateralRenewal.anchor_unique (fun j => gap (-j))
    (fun j => (gap 0 : ℝ) - BilateralRenewal.anchor gap (1 - j)) _ _ i
  · have hOne := BilateralRenewal.anchor_succ gap 0
    simpa only [zero_add, BilateralRenewal.anchor_zero, add_zero, sub_zero] using sub_eq_zero.mpr hOne.symm
  · intro j
    have h := BilateralRenewal.anchor_succ gap (-j)
    rw [show -j + 1 = 1 - j by omega] at h
    rw [show 1 - (j + 1) = -j by omega]
    linarith

theorem busyStart_reverse (data : Base) (i : ℤ) :
    busyStart (reverseBase data) i = roof data - busyStart data (-i) - ((data.1 (-i)).1 : ℝ) := by
  have hGaps : gaps (reverseBase data) = fun j => gaps data (-j) := funext (gaps_reverse data)
  unfold busyStart
  rw [hGaps, anchor_reverse]
  have hStep := BilateralRenewal.anchor_succ (gaps data) (-i)
  rw [show -i + 1 = 1 - i by omega] at hStep
  have hIndex : -(i - 1) - 1 = -i := by omega
  simp only [reverseBase, hIndex, roof, gaps, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_natCast] at *
  linarith

theorem gaps_shift (data : Base) : gaps (shiftBase data) = fun i => gaps data (i + 1) := by
  funext i
  unfold gaps shiftBase
  dsimp only
  rw [show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]

theorem busyStart_shift (data : Base) (i : ℤ) :
    busyStart (shiftBase data) i = busyStart data (i + 1) - roof data := by
  unfold busyStart
  rw [gaps_shift, BilateralRenewal.anchor_relabel]
  have hOne := BilateralRenewal.anchor_succ (gaps data) 0
  simp only [zero_add, BilateralRenewal.anchor_zero, add_zero] at hOne
  simp only [shiftBase, roof]
  rw [hOne]
  have hIndex : i - 1 + 1 = i + 1 - 1 := by omega
  rw [hIndex]
  ring

abbrev Event := ℝ × ℝ

def shiftEvent (offset : ℝ) (event : Event) : Event := (event.1 + offset, event.2 + offset)
def moveEvent (h : ℝ) (event : Event) : Event := (event.1 - h, event.2 - h)
def reverseEvent (event : Event) : Event := (-event.2, -event.1)

theorem measurable_shiftEvent (offset : ℝ) : Measurable (shiftEvent offset) :=
  (measurable_fst.add_const offset).prodMk (measurable_snd.add_const offset)
theorem measurable_moveEvent (h : ℝ) : Measurable (moveEvent h) :=
  (measurable_fst.sub_const h).prodMk (measurable_snd.sub_const h)
theorem measurable_reverseEvent : Measurable reverseEvent := measurable_snd.neg.prodMk measurable_fst.neg

noncomputable def cycleRecords (pair : Base × ℝ) (i : ℤ) : List Event :=
  (pair.1.1 i).2.map (shiftEvent (busyStart pair.1 i - pair.2))

noncomputable def observe (pair : Base × ℝ) : Measure Event :=
  Measure.sum (fun i : ℤ => FiniteCounting.counting (cycleRecords pair i))

theorem measurable_cycleRecords (i : ℤ) : Measurable (fun pair : Base × ℝ => cycleRecords pair i) := by
  have hList : Measurable (fun pair : Base × ℝ => (pair.1.1 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst.fst)
  have hOffset : Measurable (fun pair : Base × ℝ => busyStart pair.1 i - pair.2) :=
    ((measurable_busyStart i).comp measurable_fst).sub measurable_snd
  exact FiniteListSpace.measurable_map _ hList _
    ((measurable_snd.fst.add (hOffset.comp measurable_fst)).prodMk
      (measurable_snd.snd.add (hOffset.comp measurable_fst)))

theorem measurable_observe : Measurable observe :=
  FiniteCounting.measurable_sum _ (fun i => FiniteCounting.measurable_counting.comp (measurable_cycleRecords i))

noncomputable def moveOrigin (h : ℝ) (events : Measure Event) : Measure Event := events.map (moveEvent h)
noncomputable def reversePath (events : Measure Event) : Measure Event := events.map reverseEvent

theorem measurable_moveOrigin (h : ℝ) : Measurable (moveOrigin h) := Measure.measurable_map _ (measurable_moveEvent h)
theorem measurable_reversePath : Measurable reversePath := Measure.measurable_map _ measurable_reverseEvent

theorem moveOrigin_inverse (h : ℝ) (events : Measure Event) : moveOrigin h (moveOrigin (-h) events) = events := by
  rw [moveOrigin, moveOrigin, Measure.map_map (measurable_moveEvent h) (measurable_moveEvent (-h))]
  have hId : moveEvent h ∘ moveEvent (-h) = id := by
    funext event
    rcases event with ⟨a, d⟩
    simp only [moveEvent, Function.comp_apply, id_def]
    congr 1 <;> ring
  rw [hId, Measure.map_id]

theorem observe_phase (data : Base) (t h : ℝ) : observe (data, t + h) = moveOrigin h (observe (data, t)) := by
  rw [observe, moveOrigin, observe, Measure.map_sum (measurable_moveEvent h).aemeasurable]
  apply congrArg Measure.sum
  funext i
  rw [← FiniteCounting.counting_map _ _ (measurable_moveEvent h)]
  apply congrArg FiniteCounting.counting
  unfold cycleRecords
  rw [List.map_map]
  apply List.map_congr_left
  intro event _
  dsimp only [shiftEvent, moveEvent, Function.comp_apply]
  congr 1 <;> ring

theorem cycleRecords_reverse (data : Base) (t : ℝ) (i : ℤ) :
    cycleRecords (reverseBase data, roof data - t) i = (cycleRecords (data, t) (-i)).map reverseEvent := by
  unfold cycleRecords
  rw [busyStart_reverse]
  dsimp only [reverseBase, LCFSBusyLaw.reverseTrace]
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro event _
  dsimp only [shiftEvent, reverseEvent, Function.comp_apply]
  congr 1 <;> ring

theorem observe_reverse (pair : Base × ℝ) :
    observe (CycleReversal.reverse reverseBase roof pair) = reversePath (observe pair) := by
  rcases pair with ⟨data, t⟩
  let f : ℤ → Measure Event := fun i => (FiniteCounting.counting (cycleRecords (data, t) i)).map reverseEvent
  have hLeft : observe (CycleReversal.reverse reverseBase roof (data, t)) = Measure.sum (fun i : ℤ => f (-i)) := by
    apply congrArg Measure.sum
    funext i
    change FiniteCounting.counting (cycleRecords (reverseBase data, roof data - t) i) = f (-i)
    rw [cycleRecords_reverse, FiniteCounting.counting_map _ _ measurable_reverseEvent]
  have hSum : Measure.sum (fun i : ℤ => f (-i)) = Measure.sum f :=
    Measure.sum_comp_equiv (⟨fun i : ℤ => -i, fun i => -i, neg_neg, neg_neg⟩ : ℤ ≃ ℤ) f
  rw [hLeft, hSum]
  exact (Measure.map_sum measurable_reverseEvent.aemeasurable).symm

theorem cycleRecords_shift (data : Base) (t : ℝ) (i : ℤ) :
    cycleRecords (shiftBase data, t) i = cycleRecords (data, t + roof data) (i + 1) := by
  change (data.1 (i + 1)).2.map (shiftEvent (busyStart (shiftBase data) i - t)) = _
  rw [busyStart_shift]
  apply List.map_congr_left
  intro event _
  dsimp only [cycleRecords, shiftEvent]
  congr 1 <;> ring

theorem observe_cycle (data : Base) (t : ℝ) : observe (data, t + roof data) = observe (shiftBase data, t) := by
  symm
  have hEq : observe (shiftBase data, t) =
      Measure.sum (fun i : ℤ => FiniteCounting.counting (cycleRecords (data, t + roof data) (i + 1))) := by
    apply congrArg Measure.sum
    funext i
    exact congrArg FiniteCounting.counting (cycleRecords_shift data t i)
  rw [hEq]
  let f : ℤ → Measure Event := fun i => FiniteCounting.counting (cycleRecords (data, t + roof data) i)
  have hSum : Measure.sum (fun i : ℤ => f (i + 1)) = Measure.sum f :=
    Measure.sum_comp_equiv (Equiv.addRight (1 : ℤ)) f
  exact hSum

theorem busy_preserving {rate : ℝ≥0} (hr : 0 < rate) (i : ℤ) :
    MeasurePreserving (fun data : Base => data.1 i) (baseLaw rate) (LCFSBusyLaw.traceLaw rate) := by
  have := EquilibriumExponential.gapProcess_probability hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate) i).comp measurePreserving_fst

theorem idle_preserving {rate : ℝ≥0} (hr : 0 < rate) (i : ℤ) :
    MeasurePreserving (fun data : Base => data.2 i) (baseLaw rate) (EquilibriumExponential.gapMeasure rate) := by
  have := EquilibriumExponential.gapMeasure_probability hr
  have := EquilibriumExponential.gapProcess_probability hr
  exact (measurePreserving_eval_infinitePi (fun _ : ℤ => EquilibriumExponential.gapMeasure rate) i).comp
    (measurePreserving_snd (μ := Measure.infinitePi (fun _ : ℤ => LCFSBusyLaw.traceLaw rate)))

theorem roof_integrable {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Integrable roof (baseLaw rate) := by
  have hBusy := (busy_preserving hr 0).integrable_comp_of_integrable (LCFSBusyLaw.duration_integrable rate hRate)
  have hIdle (i : ℤ) := (idle_preserving hr i).integrable_comp_of_integrable (EquilibriumExponential.gapMeasure_integrable hr)
  have hInt : Integrable (fun data : Base => (data.2 (-1) : ℝ) / 2 + (data.2 0 : ℝ) / 2 + ((data.1 0).1 : ℝ))
      (baseLaw rate) := ((hIdle (-1)).div_const 2 |>.add ((hIdle 0).div_const 2)).add hBusy
  convert hInt using 1
  funext data
  simp only [roof, gaps, zero_sub, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]
  ring

theorem roof_mean_positive {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    0 < ∫ data : Base, roof data ∂baseLaw rate := by
  have := baseLaw_probability hr
  have hBusy := (busy_preserving hr 0).quasiMeasurePreserving.ae (LCFSBusyLaw.ae_duration_positive rate)
  have hBound : (1 : ℝ) ≤ ∫ data : Base, roof data ∂baseLaw rate := by
    have h := integral_mono_ae (integrable_const (1 : ℝ)) (roof_integrable hr hRate) ?_
    · simpa using h
    · filter_upwards [hBusy] with data hData
      change (1 : ℝ) ≤ roof data
      have hCount : (1 : ℝ) ≤ ((data.1 0).1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hData)
      change 1 ≤ ((data.2 (0 - 1) + data.2 0) / 2 : ℝ≥0) + ((data.1 0).1 : ℝ)
      exact hCount.trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
  linarith

noncomputable def frequency (rate : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((∫ data : Base, roof data ∂baseLaw rate)⁻¹)

noncomputable def sampleLaw (rate : ℝ≥0) : Measure (Base × ℝ) :=
  CycleReversal.law (baseLaw rate) roof (frequency rate)

theorem sampleLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (sampleLaw rate) := by
  have := baseLaw_probability hr
  apply CycleReversal.law_probability _ _ measurable_roof
  change ENNReal.ofReal ((∫ data : Base, roof data ∂baseLaw rate)⁻¹) * _ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (roof_integrable hr hRate)
    (Eventually.of_forall (fun data => NNReal.coe_nonneg (gaps data 0))),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (roof_mean_positive hr hRate).le),
    inv_mul_cancel₀ (ne_of_gt (roof_mean_positive hr hRate)), ENNReal.ofReal_one]

noncomputable def pathLaw (rate : ℝ≥0) : Measure (Measure Event) := (sampleLaw rate).map observe

theorem pathLaw_probability {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (pathLaw rate) := by
  have := sampleLaw_probability hr hRate
  unfold pathLaw
  infer_instance

/-- Full stationary joint law of all marked job arrival/departure intervals. -/
theorem pathLaw_stationary {rate : ℝ≥0} (hr : 0 < rate) (h : ℝ) :
    MeasurePreserving (moveOrigin h) (pathLaw rate) (pathLaw rate) := by
  have := baseLaw_probability hr
  refine ⟨measurable_moveOrigin h, ?_⟩
  unfold pathLaw sampleLaw
  rw [CycleReversal.observable_law_eq_cycle _ _ measurable_roof _ _ measurable_observe]
  exact CycleStationarity.law_stationary (baseLaw rate) roof measurable_roof
    (fun data => NNReal.coe_nonneg (gaps data 0)) shiftBase (shiftBase_preserving hr)
    observe measurable_observe moveOrigin measurable_moveOrigin moveOrigin_inverse
    observe_phase observe_cycle (frequency rate) h

/-- The full random-phase, length-biased path law is invariant under time
reversal and exchanging each packet's arrival and departure. -/
theorem pathLaw_reverse_preserving {rate : ℝ≥0} (hr : 0 < rate) :
    MeasurePreserving reversePath (pathLaw rate) (pathLaw rate) := by
  have := baseLaw_probability hr
  exact CycleReversal.observable_reverse_preserving (baseLaw rate) reverseBase (reverseBase_preserving hr)
    roof measurable_roof roof_reverse (frequency rate) observe measurable_observe
    reversePath measurable_reversePath observe_reverse

noncomputable def arrivalProcess (path : Measure Event) : Measure ℝ := path.map Prod.fst
noncomputable def departureProcess (path : Measure Event) : Measure ℝ := path.map Prod.snd

theorem measurable_arrivalProcess : Measurable arrivalProcess := Measure.measurable_map _ measurable_fst
theorem measurable_departureProcess : Measurable departureProcess := Measure.measurable_map _ measurable_snd

theorem reverse_swaps (path : Measure Event) :
    departureProcess path = PoissonDeparture.reflect (arrivalProcess (reversePath path)) := by
  unfold departureProcess PoissonDeparture.reflect arrivalProcess reversePath
  rw [Measure.map_map measurable_fst measurable_reverseEvent,
    Measure.map_map measurable_neg (measurable_fst.comp measurable_reverseEvent)]
  congr 1
  funext event
  exact (neg_neg event.2).symm

/-- No path-reversal hypothesis is supplied by the caller: it is the
constructed LCFS busy/idle path law above. The remaining input premise is
the full independent-increment Poisson counting-process assertion. -/
theorem poisson_departures {rate : ℝ≥0} (hr : 0 < rate)
    (hInput : PoissonDeparture.IsPoisson arrivalProcess rate (pathLaw rate)) :
    PoissonDeparture.IsPoisson departureProcess rate (pathLaw rate) :=
  PoissonDeparture.poisson_departures_of_time_reversal hInput measurable_departureProcess
    reversePath (pathLaw_reverse_preserving hr) (Eventually.of_forall reverse_swaps)

/-- The constructed marked interval law is a genuine stationary reversible
probability law in the stable regime. Its Poisson-output implication assumes
only the stated Poisson-input property, not a reversal or stationarity certificate. -/
theorem stationary_reversal_and_output {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (pathLaw rate) ∧
      (∀ h : ℝ, MeasurePreserving (moveOrigin h) (pathLaw rate) (pathLaw rate)) ∧
      MeasurePreserving reversePath (pathLaw rate) (pathLaw rate) ∧
      (PoissonDeparture.IsPoisson arrivalProcess rate (pathLaw rate) →
        PoissonDeparture.IsPoisson departureProcess rate (pathLaw rate)) :=
  ⟨pathLaw_probability hr hRate, pathLaw_stationary hr, pathLaw_reverse_preserving hr, poisson_departures hr⟩

end ButterflyQueues.LCFSCycles
