module
public import ButterflyQueues.PSBusyTraceValidity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PSRawBusy
abbrev Raw := Unit ⊕ (Σ n, PSVirtualPattern.Frame n)
def record : Raw → PSBusyTrace.Trace
  | .inl _ => PSBusyTrace.single
  | .inr ⟨n, data⟩ => PSBusyTrace.trace n data

theorem measurable_record : Measurable record := by
  apply Measurable.sumElim
  · exact measurable_const
  · intro s hs
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
    change ∀ n, MeasurableSet ((fun data => PSBusyTrace.trace n data) ⁻¹' s)
    exact fun n => (PSBusyTrace.measurable_trace n) hs

def regular : Set Raw := {x | match x with
  | .inl _ => True
  | .inr ⟨n, data⟩ => data ∈ PSVirtualPattern.admissible n}

theorem measurableSet_regular : MeasurableSet regular := by
  apply measurableSet_sum_iff.mpr
  constructor
  · exact MeasurableSet.univ
  · rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
    change ∀ n, MeasurableSet (PSVirtualPattern.admissible n)
    exact PSVirtualPattern.measurableSet_admissible

theorem regular_valid {x : Raw} (hx : x ∈ regular) : PSBusyTraceValidity.Valid (record x) := by
  cases x with
  | inl x => exact PSBusyTraceValidity.single_valid
  | inr x => exact PSBusyTraceValidity.trace_valid x.1 hx

def component (rate : NNReal) : ℕ → Measure Raw
  | 0 => PSPoissonBusyInput.virtualInputLaw 0 rate Set.univ • Measure.dirac (.inl ())
  | n + 1 => (PSVirtualPattern.referenceLaw n rate).map (fun data => .inr ⟨n, data⟩)

def law (rate : NNReal) : Measure Raw := Measure.sum (component rate)

theorem measurable_embed (n : ℕ) : Measurable (fun data : PSVirtualPattern.Frame n => (Sum.inr ⟨n, data⟩ : Raw)) :=
  measurable_inr.comp (by
    intro s hs
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf] at hs
    change ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) at hs
    exact hs n)

theorem component_record (rate : NNReal) (m : ℕ) :
    (component rate m).map record = PSBusyTrace.component rate m := by
  cases m with
  | zero =>
      rw [component, Measure.map_smul _ measurable_record.aemeasurable,
        Measure.map_dirac' measurable_record]
      rfl
  | succ n =>
      rw [component, Measure.map_map measurable_record (measurable_embed n)]
      rfl

theorem record_law (rate : NNReal) : (law rate).map record = PSBusyTrace.law rate := by
  rw [law, Measure.map_sum measurable_record.aemeasurable]
  simp_rw [component_record]
  rfl

theorem component_regular (rate : NNReal) (m : ℕ) : ∀ᵐ x ∂component rate m, x ∈ regular := by
  cases m with
  | zero =>
      apply Measure.ae_smul_measure
      exact (ae_dirac_iff (by exact measurableSet_regular)).mpr trivial
  | succ n =>
      exact (ae_map_iff (measurable_embed n).aemeasurable measurableSet_regular).mpr
        (PSVirtualInputTimes.reference_admissible n rate)

theorem law_regular (rate : NNReal) : ∀ᵐ x ∂law rate, x ∈ regular := by
  exact (Measure.ae_sum_iff).mpr (component_regular rate)
theorem law_probability {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    IsProbabilityMeasure (law rate) := by
  letI := PSBusyTrace.law_probability hr hRate
  constructor
  have h := congrArg (fun μ : Measure PSBusyTrace.Trace => μ Set.univ) (record_law rate)
  rw [Measure.map_apply measurable_record MeasurableSet.univ, Set.preimage_univ] at h
  exact h.trans (measure_univ : PSBusyTrace.law rate Set.univ = 1)

theorem regular_positive {x : Raw} (hx : x ∈ regular) : 1 ≤ (record x).1 := by
  cases x with
  | inl x => exact le_rfl
  | inr x => change 1 ≤ x.1 + 2; omega
end ButterflyQueues.PSRawBusy