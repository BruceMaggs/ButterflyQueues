module
public import ButterflyQueues.LCFSBusyRegeneration

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSInfiniteRegeneration
open LCFSBusyRegeneration
open LCFSTermination (Raw)

def restart (sample : Raw) : Raw := (peel sample).2

def cycles (sample : Raw) (n : ℕ) : Block := (peel (restart^[n] sample)).1

theorem cycles_restart (sample : Raw) (n : ℕ) :
    cycles (restart sample) n = cycles sample (n + 1) := by
  simp [cycles, Function.iterate_succ_apply]

theorem cyclePrefix_eq (n : ℕ) (sample : Raw) :
    cyclePrefix n sample = (PoissonPattern.takeMarks n (cycles sample), restart^[n] sample) := by
  induction n generalizing sample with
  | zero => rfl
  | succ n ih =>
    simp only [cyclePrefix]
    rw [ih]
    apply Prod.ext
    · simp only [PoissonPattern.takeMarks, PoissonPattern.vectorList, List.ofFn_succ]
      congr 1
    · exact (Function.iterate_succ_apply restart n sample).symm

theorem measurable_cycles {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    Measurable cycles := by
  have hp := (peel_preserving hr hRate).measurable
  have hs : Measurable restart := measurable_snd.comp hp
  exact measurable_pi_iff.mpr (fun n => measurable_fst.comp (hp.comp (hs.iterate n)))

theorem prefix_law {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (n : ℕ) :
    (unitLaw (rate : ℝ)).map (fun sample => PoissonPattern.takeMarks n (cycles sample)) =
      listLaw (rate : ℝ) n := by
  have := listLaw_probability hr n
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (unitLaw (rate : ℝ)) := by unfold unitLaw LCFSEventIteration.source LCFSEventIteration.tailLaw; infer_instance
  have h := (measurePreserving_fst (μ := listLaw (rate : ℝ) n) (ν := unitLaw (rate : ℝ))).comp
    (prefix_preserving hr hRate n)
  convert h.map_eq using 1
  congr 1
  funext sample
  rw [Function.comp_apply, cyclePrefix_eq]

/-- Equality of all finite initial list laws determines a process on natural indices. -/
theorem eq_infinitePi_of_prefixes {E : Type*} [MeasurableSpace E] [Inhabited E]
    (μ : Measure E) [IsProbabilityMeasure μ] (ν : Measure (ℕ → E))
    (hPrefix : ∀ n, ν.map (PoissonPattern.takeMarks n) =
      (Measure.infinitePi (fun _ : ℕ => μ)).map (PoissonPattern.takeMarks n)) :
    ν = Measure.infinitePi (fun _ : ℕ => μ) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let n := s.sup id + 1
  let box : Set (List E) := {items | ∀ i ∈ s, items[i]?.getD default ∈ t i}
  have hBox : MeasurableSet box := by
    convert
      MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ : i ∈ s =>
        (ht i).preimage (FiniteListSpace.measurable_getD i))) using 1
    ext items
    simp only [box, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  have hPreimage : PoissonPattern.takeMarks n ⁻¹' box = Set.pi (↑s) t := by
    ext sample
    change (∀ i ∈ s, (PoissonPattern.takeMarks n sample)[i]?.getD default ∈ t i) ↔
      ∀ i ∈ s, sample i ∈ t i
    have hGet (i : ℕ) (hi : i ∈ s) :
        (PoissonPattern.takeMarks n sample)[i]?.getD default = sample i := by
      have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      change (List.ofFn (fun j : Fin n => sample j))[i]?.getD default = sample i
      rw [List.getElem?_ofFn]
      simp only [hin, ↓reduceDIte, Option.getD_some]
    constructor <;> intro h i hi
    · simpa only [hGet i hi] using h i hi
    · simpa only [hGet i hi] using h i hi
  have h := congrArg (fun law : Measure (List E) => law box) (hPrefix n)
  rw [Measure.map_apply (PoissonPattern.measurable_prefix n) hBox,
    Measure.map_apply (PoissonPattern.measurable_prefix n) hBox, hPreimage] at h
  exact h.trans (Measure.infinitePi_pi (fun _ : ℕ => μ) (fun i _ => ht i))

/-- The full infinite sequence of cycles extracted from the actual source is iid. -/
theorem cycles_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving cycles (unitLaw (rate : ℝ))
      (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ))) := by
  have := LCFSTraceCovariance.concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  refine ⟨measurable_cycles hr hRate, eq_infinitePi_of_prefixes _ _ (fun n => ?_)⟩
  rw [Measure.map_map (PoissonPattern.measurable_prefix n) (measurable_cycles hr hRate)]
  exact (prefix_law hr hRate n).trans (iid_prefix_preserving hr n).map_eq.symm
/-- Restarting after a whole busy/idle block preserves the fresh-source law. -/
theorem restart_preserving {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    MeasurePreserving restart (unitLaw (rate : ℝ)) (unitLaw (rate : ℝ)) := by
  have := LCFSTraceCovariance.concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  have : IsProbabilityMeasure (unitLaw (rate : ℝ)) := by
    unfold unitLaw LCFSEventIteration.source LCFSEventIteration.tailLaw
    infer_instance
  exact measurePreserving_snd.comp (peel_preserving hr hRate)

/-- The complete future cycle sequence is independent of any extracted prefix. -/
theorem prefix_future_preserving {rate : ℝ≥0} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (n : ℕ) :
    MeasurePreserving (fun sample =>
      (PoissonPattern.takeMarks n (cycles sample), cycles (restart^[n] sample)))
      (unitLaw (rate : ℝ))
      ((listLaw (rate : ℝ) n).prod
        (Measure.infinitePi (fun _ : ℕ => blockLaw (rate : ℝ)))) := by
  have := listLaw_probability hr n
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (unitLaw (rate : ℝ)) := by
    unfold unitLaw LCFSEventIteration.source LCFSEventIteration.tailLaw
    infer_instance
  convert ((MeasurePreserving.id (listLaw (rate : ℝ) n)).prod
    (cycles_preserving hr hRate)).comp (prefix_preserving hr hRate n) using 1
  funext sample
  simp only [Function.comp_apply, cyclePrefix_eq, Prod.map_apply, id_eq]

/-- Each extracted cycle has positive finite work, positive idle time,
and a finite packet-lifetime measure, simultaneously over all indices. -/
theorem ae_cycles_regular {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ sample ∂unitLaw (rate : ℝ), ∀ n,
      0 < (cycles sample n).1.1 ∧ 0 < (cycles sample n).2 ∧
        IsFiniteMeasure (cycles sample n).1.2 := by
  have := LCFSTraceCovariance.concreteLaw_probability hr
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < rate from hr)
  have : IsProbabilityMeasure (blockLaw (rate : ℝ)) := by unfold blockLaw; infer_instance
  apply ae_all_iff.mpr
  intro n
  have hEval := (measurePreserving_eval_infinitePi
    (fun _ : ℕ => blockLaw (rate : ℝ)) n).comp (cycles_preserving hr hRate)
  have hBusy : ∀ᵐ block ∂blockLaw (rate : ℝ),
      0 < block.1.1 ∧ IsFiniteMeasure block.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((LCFSTraceCovariance.concreteLaw_positive (rate : ℝ)).and
        (LCFSTraceCovariance.concreteLaw_finite (rate : ℝ)))
  have hIdle : ∀ᵐ block ∂blockLaw (rate : ℝ), 0 < block.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (QueueInput.expMeasure_ae_pos (show (0 : ℝ) < rate from hr))
  have hBlock : ∀ᵐ block ∂blockLaw (rate : ℝ),
      0 < block.1.1 ∧ 0 < block.2 ∧ IsFiniteMeasure block.1.2 := by
    filter_upwards [hBusy, hIdle] with block hb hi
    exact ⟨hb.1, hi, hb.2⟩
  exact hEval.quasiMeasurePreserving.ae hBlock
end ButterflyQueues.LCFSInfiniteRegeneration