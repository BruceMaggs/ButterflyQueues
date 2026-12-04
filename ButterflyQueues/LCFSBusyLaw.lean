module
public import ButterflyQueues.LCFSTreeMeasurable
public import ButterflyQueues.LCFSExplorationMoment
public import Mathlib.Probability.Independence.InfinitePi

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace

namespace ButterflyQueues.LCFSBusyLaw
open LCFSBusyTree LCFSDecode

abbrev Marks := ℕ → ℕ → unitInterval
abbrev Sample := (ℤ → ℕ) × Marks
abbrev Trace := ℕ × List (ℝ × ℝ)

noncomputable def marksLaw : Measure Marks :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))

instance : IsProbabilityMeasure marksLaw := by unfold marksLaw; infer_instance

noncomputable def law (rate : ℝ≥0) : Measure Sample :=
  (QueueInput.inputLaw (poissonMeasure rate)).prod marksLaw

instance (rate : ℝ≥0) : IsProbabilityMeasure (law rate) := by unfold law; infer_instance

def reflectSample (sample : Sample) : Sample := (sample.1, reflectMarks sample.2)

theorem reflectMarks_preserving : MeasurePreserving reflectMarks marksLaw marksLaw := by
  have hRow : MeasurePreserving (fun row : ℕ → unitInterval => fun i => unitInterval.symm (row i))
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))) := by
    refine ⟨measurable_pi_iff.mpr (fun i => unitInterval.measurable_symm.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => unitInterval.measurable_symm)]
    simp_rw [unitInterval.measurePreserving_symm.map_eq]
  refine ⟨measurable_pi_iff.mpr (fun i => hRow.measurable.comp (measurable_pi_apply i)), ?_⟩
  unfold marksLaw
  change (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).map
    (fun marks : Marks => fun i j => unitInterval.symm (marks i j)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => hRow.measurable)]
  simp_rw [hRow.map_eq]

theorem reflectSample_preserving (rate : ℝ≥0) :
    MeasurePreserving reflectSample (law rate) (law rate) :=
  (MeasurePreserving.id _).prod reflectMarks_preserving

noncomputable def busyTree (sample : Sample) : LCFSBusyTree.Tree :=
  tree (LCFSExplorationMoment.coordinates sample.1) sample.2
    (LCFSOffspring.stop (LCFSExplorationMoment.coordinates sample.1))

theorem measurable_busyTree : Measurable busyTree := by
  have hData : Measurable (fun sample : Sample => (LCFSExplorationMoment.coordinates sample.1, sample.2)) :=
    (LCFSExplorationMoment.measurable_coordinates.comp measurable_fst).prodMk measurable_snd
  exact (LCFSTreeMeasurable.measurable_tree
    (fun data => LCFSOffspring.stop data.1) (LCFSOffspring.measurable_stop.comp measurable_fst)).comp hData

noncomputable def observe (sample : Sample) : Trace := LCFSTreeMeasurable.code (busyTree sample)

theorem measurable_observe : Measurable observe := LCFSTreeMeasurable.measurable_code.comp measurable_busyTree

noncomputable def reverseTrace (trace : Trace) : Trace :=
  (trace.1, trace.2.map (fun p => ((trace.1 : ℝ) - p.2, (trace.1 : ℝ) - p.1)))

theorem measurable_reverseTrace : Measurable reverseTrace := by
  have hLength : Measurable (fun trace : Trace => (trace.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  exact measurable_fst.prodMk (FiniteListSpace.measurable_map _ measurable_snd _
    (((hLength.comp measurable_fst).sub measurable_snd.snd).prodMk
      ((hLength.comp measurable_fst).sub measurable_snd.fst)))

theorem reverseTrace_involutive : Function.Involutive reverseTrace := by
  intro trace
  rcases trace with ⟨length, records⟩
  simp only [reverseTrace, List.map_map]
  congr 1
  convert List.map_id records using 2
  funext p
  simp only [Function.comp_apply, id_def, sub_sub_cancel]

theorem uniform_ae_injective :
    ∀ᵐ row ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)), Function.Injective row := by
  have hDiagonal : ((volume : Measure unitInterval).prod volume) {pair : unitInterval × unitInterval | pair.1 = pair.2} = 0 := by
    have hs : MeasurableSet {pair : unitInterval × unitInterval | pair.1 = pair.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hs]
    simp
  have hAvoid : ∀ᵐ pair : unitInterval × unitInterval ∂(volume : Measure unitInterval).prod volume,
      pair.1 ≠ pair.2 := by
    rw [ae_iff]
    simpa only [not_not] using hDiagonal
  have hPair (i j : ℕ) (hij : i ≠ j) : ∀ᵐ row ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)), row i ≠ row j := by
    have hp : MeasurePreserving (fun row : ℕ → unitInterval => (row i, row j))
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))
        ((volume : Measure unitInterval).prod volume) :=
      ⟨((measurable_pi_apply i).prodMk (measurable_pi_apply j)), Measure.infinitePi_map_eval_prod hij⟩
    exact hp.quasiMeasurePreserving.ae hAvoid
  have hAll : ∀ᵐ row ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)),
      ∀ i j : ℕ, i ≠ j → row i ≠ row j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => False.elim (h hij))
    · exact (hPair i j hij).mono (fun _ h _ => h)
  filter_upwards [hAll] with row hRow
  intro i j hEq
  by_contra hNe
  exact hRow i j hNe hEq

theorem ae_marks_injective : ∀ᵐ marks ∂marksLaw, ∀ i, Function.Injective (marks i) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))) i).quasiMeasurePreserving.ae uniform_ae_injective

theorem ae_observe_reversal (rate : ℝ≥0) :
    (observe ∘ reflectSample) =ᵐ[law rate] reverseTrace ∘ observe := by
  have hMarks := (measurePreserving_snd (μ := QueueInput.inputLaw (poissonMeasure rate))).quasiMeasurePreserving.ae ae_marks_injective
  filter_upwards [hMarks] with sample hSample
  have hRegular : Regular (busyTree sample) := tree_regular _ _ hSample _
  have hTree : busyTree (reflectSample sample) = reverse (busyTree sample) := tree_reflection _ _ _
  have hRecords := packets_reversal (busyTree sample) hRegular
  change LCFSTreeMeasurable.code (busyTree (reflectSample sample)) = reverseTrace (LCFSTreeMeasurable.code (busyTree sample))
  rw [hTree]
  unfold LCFSTreeMeasurable.code reverseTrace LCFSTreeMeasurable.points
  rw [count_reverse, hRecords, List.map_map]
  simp only [List.map_map, Function.comp_def, Packet.reverse]

noncomputable def traceLaw (rate : ℝ≥0) : Measure Trace := (law rate).map observe

instance (rate : ℝ≥0) : IsProbabilityMeasure (traceLaw rate) := by unfold traceLaw; infer_instance

/-- Reversal of the whole finite marked busy-period trace, with an actual
Poisson offspring law and independent uniform service-position marks. -/
theorem reverseTrace_preserving (rate : ℝ≥0) :
    MeasurePreserving reverseTrace (traceLaw rate) (traceLaw rate) := by
  refine ⟨measurable_reverseTrace, ?_⟩
  unfold traceLaw
  rw [Measure.map_map measurable_reverseTrace measurable_observe,
    ← Measure.map_congr (ae_observe_reversal rate),
    ← Measure.map_map measurable_observe (reflectSample_preserving rate).measurable,
    (reflectSample_preserving rate).map_eq]

theorem duration_integrable (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    Integrable (fun trace : Trace => (trace.1 : ℝ)) (traceLaw rate) := by
  have hStop := (measurePreserving_fst (μ := QueueInput.inputLaw (poissonMeasure rate))
    (ν := marksLaw)).integrable_comp_of_integrable (LCFSExplorationMoment.stop_integrable rate hRate)
  have hFinite := (measurePreserving_fst (μ := QueueInput.inputLaw (poissonMeasure rate)) (ν := marksLaw)).quasiMeasurePreserving.ae
    (LCFSOffspring.ae_finite rate hRate)
  have hDuration : Integrable (fun sample : Sample => (count (busyTree sample) : ℝ)) (law rate) := by
    apply hStop.congr
    filter_upwards [hFinite] with sample hSample
    change LCFSOffspring.Finite (LCFSExplorationMoment.coordinates sample.1) at hSample
    exact congrArg (fun n : ℕ => (n : ℝ)) (tree_count _ _ hSample).symm
  have hm : Measurable (fun trace : Trace => (trace.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  exact (integrable_map_measure hm.aestronglyMeasurable measurable_observe.aemeasurable).mpr hDuration

theorem ae_duration_positive (rate : ℝ≥0) : ∀ᵐ trace ∂traceLaw rate, 0 < trace.1 := by
  unfold traceLaw
  apply (ae_map_iff measurable_observe.aemeasurable (measurableSet_lt measurable_const measurable_fst)).mpr
  exact Eventually.of_forall (fun sample => count_positive (busyTree sample))

theorem duration_integral_ge_one (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    1 ≤ ∫ trace : Trace, (trace.1 : ℝ) ∂traceLaw rate := by
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (duration_integrable rate hRate)
    ((ae_duration_positive rate).mono (fun trace ht => by
      change (1 : ℝ) ≤ (trace.1 : ℝ)
      exact_mod_cast (Nat.succ_le_of_lt ht)))
  simpa using h

end ButterflyQueues.LCFSBusyLaw
