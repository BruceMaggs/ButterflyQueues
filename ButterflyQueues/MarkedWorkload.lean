module
public import ButterflyQueues.StationaryWorkloadLaw
public import ButterflyQueues.StationaryFirstMerge
public import ButterflyQueues.FirstLevelDepartureStreams
public import Mathlib.MeasureTheory.Function.EssSup

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ButterflyQueues.MarkedWorkload
open MarkedCampbell

theorem essSup_le_iff_ae {E : Type*} [MeasurableSpace E]
    (f : E → ℝ≥0∞) (μ : Measure E) (r : ℝ≥0∞) :
    essSup f μ ≤ r ↔ ∀ᵐ x ∂μ, f x ≤ r := by
  constructor
  · intro h
    exact (ENNReal.ae_le_essSup f).mono (fun _ hx => hx.trans h)
  · exact essSup_le_of_ae_le r

theorem measurable_essSup_measure {E : Type*} [MeasurableSpace E]
    (f : E → ℝ≥0∞) (hf : Measurable f) : Measurable (fun μ : Measure E => essSup f μ) := by
  apply measurable_of_Iic
  intro r
  have hSet : (fun μ : Measure E => essSup f μ) ⁻¹' Set.Iic r =
      {μ | μ {x | ¬ f x ≤ r} = 0} := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, essSup_le_iff_ae, ae_iff]
  rw [hSet]
  exact (measurableSet_singleton 0).preimage
    (Measure.measurable_coe (measurableSet_le hf measurable_const).compl)

noncomputable def remaining (t : ℝ) (event : Mark) : ℝ≥0∞ :=
  if event.1 ≤ t then ENNReal.ofReal (departureEpoch event - t) else 0

theorem measurable_remaining (t : ℝ) : Measurable (remaining t) := by
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (ENNReal.measurable_ofReal.comp (measurable_departureEpoch.sub_const t)) measurable_const

noncomputable def workload (events : Measure Mark) (t : ℝ) : ℝ≥0∞ :=
  essSup (remaining t) events

theorem measurable_workload (t : ℝ) : Measurable (fun events => workload events t) :=
  measurable_essSup_measure _ (measurable_remaining t)

theorem remaining_translate (t h : ℝ) (event : Mark) :
    remaining (t + h) (translate h event) = remaining t event := by
  have hCond : h + event.1 ≤ t + h ↔ event.1 ≤ t := by constructor <;> intro hx <;> linarith
  simp only [remaining, translate, departureEpoch, hCond]
  split_ifs
  · congr 1
    ring
  · rfl

theorem workload_translate (events : Measure Mark) (t h : ℝ) :
    workload (events.map (translate h)) (t + h) = workload events t := by
  unfold workload
  rw [essSup_map_measure_of_measurable (measurable_remaining (t + h))
    (measurable_translate h).aemeasurable]
  congr 1
  funext event
  exact remaining_translate t h event

theorem essSup_countingMeasure (packets : ℤ → (Unit ⊕ Mark))
    (f : Mark → ℝ≥0∞) (hf : Measurable f) :
    essSup f (countingMeasure packets) =
      ⨆ i : ℤ, Sum.elim (fun _ => 0) f (packets i) := by
  apply le_antisymm
  · apply essSup_le_of_ae_le (⨆ i : ℤ, Sum.elim (fun _ => 0) f (packets i))
    change ∀ᵐ x ∂Measure.sum (fun i => eventMeasure (packets i)), _
    apply Measure.ae_sum_iff.mpr
    intro i
    cases h : packets i with
    | inl u => simp [eventMeasure]
    | inr m =>
        simp only [eventMeasure, Sum.elim_inr]
        apply (ae_dirac_iff (measurableSet_le hf measurable_const)).mpr
        simpa only [h, Sum.elim_inr] using le_iSup (fun j => Sum.elim (fun _ => 0) f (packets j)) i
  · apply iSup_le
    intro i
    have h := ENNReal.ae_le_essSup f (μ := countingMeasure packets)
    have hi := Measure.ae_sum_iff.mp h i
    cases hp : packets i with
    | inl u => simp only [Sum.elim_inl]; exact zero_le
    | inr m =>
        have hDirac : ∀ᵐ x ∂Measure.dirac m, f x ≤ essSup f (countingMeasure packets) := by
          simpa only [eventMeasure, hp, Sum.elim_inr] using hi
        exact (ae_dirac_iff (measurableSet_le hf measurable_const)).mp hDirac

theorem iSup_selected (marks : ℤ → Bool) (port : Bool)
    (hRec : BilateralSelection.Recurs marks port) (f : ℤ → ℝ≥0∞) :
    (⨆ j, f (BilateralSelection.index marks port j)) =
      ⨆ i, if marks i = port then f i else 0 := by
  apply le_antisymm
  · apply iSup_le
    intro j
    have h := le_iSup (fun i => if marks i = port then f i else 0)
      (BilateralSelection.index marks port j)
    simpa only [ite_eq_left (BilateralSelection.index_mem marks port hRec j)] using h
  · apply iSup_le
    intro i
    split_ifs with hMark
    · obtain ⟨j, rfl⟩ := BilateralSelection.index_surjective marks port i hMark
      exact le_iSup (fun k : ℤ => f (BilateralSelection.index marks port k)) j
    · exact zero_le

/-- The retained first-level observable is the workload of the actual routed
FIFO queue, not merely some stationary function of its packet records. -/
theorem firstLevel_workload_eq (sample : StationaryFirstLevel.Sample) (phase : ℝ)
    (port : Bool) (hRec : BilateralSelection.Recurs (FirstLevelDepartureStreams.marks sample) port)
    (hStable : ∀ i : ℤ, Tendsto (Loynes.pastSum
      (StationaryFirstLevel.increment port sample) i) atTop atBot) (t : ℝ) :
    workload (StationaryFirstLevel.state (sample, phase) port) t =
      TailCoupling.bilateralWorkload
        (fun i => FirstLevelDepartureStreams.arrival sample phase
          (BilateralSelection.index (FirstLevelDepartureStreams.marks sample) port i))
        (FirstLevelDepartureStreams.indexedDeparture sample phase port) t := by
  let a := FirstLevelDepartureStreams.arrival sample phase
  let m := FirstLevelDepartureStreams.marks sample
  let d := RoutedFifo.departure a m port
  let f := fun i => if a i ≤ t then ENNReal.ofReal (d i - t) else 0
  have hTerm (i : ℤ) :
      Sum.elim (fun _ => 0) (remaining t) (StationaryFirstLevel.packets port (sample, phase) i) =
        if m i = port then f i else 0 := by
    by_cases hMark : (sample i).2 = port
    · have hm : m i = port := hMark
      simp only [StationaryFirstLevel.packets, hMark, ↓reduceIte, Sum.elim_inr,
        ite_eq_left hm, remaining]
      rw [← FirstLevelDepartureStreams.departure_eq_epoch sample phase port hStable i]
      rfl
    · have hm : m i ≠ port := hMark
      simp only [StationaryFirstLevel.packets, hMark, ↓reduceIte, Sum.elim_inl,
        ite_eq_right hm]
  change essSup (remaining t)
    (countingMeasure (StationaryFirstLevel.packets port (sample, phase))) = _
  rw [essSup_countingMeasure _ _ (measurable_remaining t)]
  trans ⨆ i : ℤ, if m i = port then f i else 0
  · exact iSup_congr hTerm
  · rw [← iSup_selected m port hRec f]
    rfl

theorem firstLevel_workload_ne_top (sample : StationaryFirstLevel.Sample) (phase : ℝ)
    (port : Bool) (hRec : BilateralSelection.Recurs (FirstLevelDepartureStreams.marks sample) port)
    (hStable : ∀ i : ℤ, Tendsto (Loynes.pastSum
      (StationaryFirstLevel.increment port sample) i) atTop atBot)
    (hFuture : Tendsto (fun n : ℕ => FirstLevelDepartureStreams.arrival sample phase (n : ℤ))
      atTop atTop) (t : ℝ) :
    workload (StationaryFirstLevel.state (sample, phase) port) t ≠ ⊤ := by
  let a := FirstLevelDepartureStreams.arrival sample phase
  let m := FirstLevelDepartureStreams.marks sample
  let d := RoutedFifo.departure a m port
  have hRoutedStable : RoutedFifo.Stable a m port := by
    intro i
    rw [FirstLevelDepartureStreams.increment_eq]
    exact hStable i
  have hAMono : Monotone a := by
    intro i j hij
    have h := BilateralRenewal.anchor_monotone (StationaryFirstLevel.gaps sample) hij
    change BilateralRenewal.anchor _ i - phase ≤ BilateralRenewal.anchor _ j - phase
    linarith
  have hDMono : Monotone d := RoutedFifo.departure_monotone a m port hRoutedStable
  obtain ⟨k, hk⟩ := ((tendsto_atTop.mp hFuture) (t + 1)).exists
  have hBound : workload (StationaryFirstLevel.state (sample, phase) port) t ≤
      ENNReal.ofReal (d ((k : ℤ) - 1) - t) := by
    rw [firstLevel_workload_eq sample phase port hRec hStable t]
    apply iSup_le
    intro j
    split_ifs with hArrived
    · have hIndex : BilateralSelection.index m port j ≤ (k : ℤ) - 1 := by
        by_contra hNot
        have hLater := hAMono (show (k : ℤ) ≤ BilateralSelection.index m port j by omega)
        change t + 1 ≤ a (k : ℤ) at hk
        change a (BilateralSelection.index m port j) ≤ t at hArrived
        linarith
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hDMono hIndex) t)
    · exact zero_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound

theorem ae_firstLevel_finite {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ configuration ∂StationaryFirstLevel.law rate p,
      ∀ port, workload (configuration port) 0 ≠ ⊤ := by
  rw [ae_all_iff]
  intro port
  have hSampling : ∀ᵐ pair ∂FirstLevelDepartureStreams.samplingLaw rate p,
      workload (StationaryFirstLevel.state pair port) 0 ≠ ⊤ := by
    apply FirstLevelDepartureStreams.ae_sampling_of_base hr p
    filter_upwards [StationaryFirstLevel.backward_drift hr p hLoad port,
      FirstLevelDepartureStreams.forward_arrival_unbounded hr p,
      FirstLevelDepartureStreams.routing_density hr p port true,
      FirstLevelDepartureStreams.routing_density hr p port false] with sample hStable hFuture hF hB
    intro phase
    have hPositive := FirstLevelDepartureStreams.port_positive p hp hp' port
    have hRec : BilateralSelection.Recurs (FirstLevelDepartureStreams.marks sample) port :=
      ⟨routing_infinite_of_density _ _ hPositive hF, routing_infinite_of_density _ _ hPositive hB⟩
    exact firstLevel_workload_ne_top sample phase port hRec hStable (hFuture phase) 0
  rw [← FirstLevelDepartureStreams.samplingLaw_map_state hr p]
  have hm : Measurable (fun configuration : StationaryFirstLevel.Snapshot =>
      workload (configuration port) 0) := (measurable_workload 0).comp (measurable_pi_apply port)
  have hs : MeasurableSet {configuration : StationaryFirstLevel.Snapshot |
      workload (configuration port) 0 ≠ ⊤} := (measurableSet_eq_fun hm measurable_const).compl
  exact (ae_map_iff StationaryFirstLevel.measurable_state.aemeasurable hs).mpr hSampling

end ButterflyQueues.MarkedWorkload
