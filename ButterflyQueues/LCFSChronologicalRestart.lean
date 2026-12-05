module
public import ButterflyQueues.LCFSTraceUniqueness
public import ButterflyQueues.LCFSStoppedLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSChronologicalRestart
attribute [local instance] Classical.propDecidable
open LCFSEventIteration
open LCFSTermination (Raw)

theorem map_if {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (s : Set E) (hs : MeasurableSet s) (f g : E → F)
    (hf : Measurable f) (hg : Measurable g) :
    μ.map (fun x => if x ∈ s then f x else g x) =
      (μ.restrict s).map f + (μ.restrict sᶜ).map g := by
  classical
  let h := fun x => if x ∈ s then f x else g x
  have hm : Measurable h := Measurable.ite hs hf hg
  calc
    μ.map h = (μ.restrict s).map h + (μ.restrict sᶜ).map h := by
      rw [← Measure.map_add _ _ hm, Measure.restrict_add_restrict_compl hs]
    _ = _ := by
      congr 1
      · apply Measure.map_congr
        filter_upwards [ae_restrict_mem hs] with x hx
        exact ite_eq_left hx
      · apply Measure.map_congr
        filter_upwards [ae_restrict_mem hs.compl] with x hx
        exact ite_eq_right hx

def arrivalSet : Set Raw := {sample | sample.2 < Queue.threshold sample.1.1}

theorem measurableSet_arrivalSet : MeasurableSet arrivalSet :=
  measurableSet_lt measurable_snd (Queue.measurable_threshold.comp measurable_fst.fst)

def advance (sample : Raw) : Raw := by
  classical
  exact if sample ∈ arrivalSet then LCFSStoppedLaw.move true sample else LCFSStoppedLaw.move false sample

theorem measurable_advance : Measurable advance :=
  Measurable.ite measurableSet_arrivalSet (LCFSStoppedLaw.measurable_move true) (LCFSStoppedLaw.measurable_move false)

def eventStateLaw (rate : ℝ) (μ : Measure Queue.History) : Measure Queue.History :=
  posterior rate Queue.threshold Queue.complete Queue.arrive true μ +
    posterior rate Queue.threshold Queue.complete Queue.arrive false μ

theorem eventStateLaw_sfinite {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] : SFinite (eventStateLaw rate μ) := by
  have := posterior_sfinite μ hr Queue.threshold Queue.complete Queue.arrive true
  have := posterior_sfinite μ hr Queue.threshold Queue.complete Queue.arrive false
  unfold eventStateLaw
  infer_instance

theorem source_add {rate : ℝ} (hr : 0 < rate) (μ ν : Measure Queue.History) [SFinite μ] [SFinite ν] :
    source rate (μ + ν) = source rate μ + source rate ν := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  unfold source
  rw [Measure.add_prod, Measure.add_prod]

theorem advance_source {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] :
    (source rate μ).map advance = source rate (eventStateLaw rate μ) := by
  have hTrue : eventSet Queue.threshold true = arrivalSet := by
    ext sample
    simp [eventSet, swapLast, LCFSEventIteration.arrivalSet, arrivalSet]
  have hFalse : eventSet Queue.threshold false = arrivalSetᶜ := by
    ext sample
    simp [eventSet, ExponentialRestart.survive, arrivalSet, not_lt]
  have hA := step_factorization μ hr Queue.threshold Queue.measurable_threshold
    (fun history => LCFSClockRestart.serviceThreshold_nonneg history.1)
    Queue.complete Queue.measurable_complete Queue.arrive Queue.measurable_arrive true
  have hC := step_factorization μ hr Queue.threshold Queue.measurable_threshold
    (fun history => LCFSClockRestart.serviceThreshold_nonneg history.1)
    Queue.complete Queue.measurable_complete Queue.arrive Queue.measurable_arrive false
  rw [stepLaw, hTrue] at hA
  rw [stepLaw, hFalse] at hC
  have := posterior_sfinite μ hr Queue.threshold Queue.complete Queue.arrive true
  have := posterior_sfinite μ hr Queue.threshold Queue.complete Queue.arrive false
  change (source rate μ).map (fun sample : Raw => if sample ∈ arrivalSet then
    LCFSStoppedLaw.move true sample else LCFSStoppedLaw.move false sample) = _
  rw [map_if _ _ measurableSet_arrivalSet _ _
    (LCFSStoppedLaw.measurable_move true) (LCFSStoppedLaw.measurable_move false)]
  change ((source rate μ).restrict arrivalSet).map (eventMap Queue.threshold Queue.complete Queue.arrive true) +
    ((source rate μ).restrict arrivalSetᶜ).map (eventMap Queue.threshold Queue.complete Queue.arrive false) = _
  rw [hA, hC, ← source_add hr]
  rfl

def stateLaw (rate : ℝ) (μ : Measure Queue.History) : Measure Queue.History :=
  μ.restrict Queue.terminal + eventStateLaw rate (μ.restrict Queue.terminalᶜ)

theorem stateLaw_sfinite {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] : SFinite (stateLaw rate μ) := by
  have := eventStateLaw_sfinite hr (μ.restrict Queue.terminalᶜ)
  unfold stateLaw
  infer_instance

/-- Full finite-event restart, including histories that have already
emptied and are absorbed. The residual gap and iid tail remain fresh. -/
theorem next_source {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] :
    (source rate μ).map LCFSTermination.next = source rate (stateLaw rate μ) := by
  have ht : MeasurableSet (historySet Queue.terminal : Set Raw) :=
    LCFSTermination.measurableSet_done
  have hNext : LCFSTermination.next = fun sample : Raw =>
      if sample ∈ historySet Queue.terminal then id sample else advance sample := rfl
  rw [hNext, map_if _ _ ht _ _ measurable_id measurable_advance, Measure.map_id,
    source_restrict_history μ hr Queue.terminal]
  have hComp : (historySet Queue.terminal : Set Raw)ᶜ = historySet Queue.terminalᶜ := rfl
  rw [hComp, source_restrict_history μ hr Queue.terminalᶜ, advance_source hr]
  have := eventStateLaw_sfinite hr (μ.restrict Queue.terminalᶜ)
  rw [← source_add hr]
  rfl

def finiteStateLaw (rate : ℝ) (μ : Measure Queue.History) : ℕ → Measure Queue.History
  | 0 => μ
  | n + 1 => stateLaw rate (finiteStateLaw rate μ n)

theorem finiteStateLaw_sfinite {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] (n : ℕ) : SFinite (finiteStateLaw rate μ n) := by
  induction n with
  | zero => exact inferInstanceAs (SFinite μ)
  | succ n ih => have := ih; exact stateLaw_sfinite hr _

theorem iterate_source {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] (n : ℕ) :
    (source rate μ).map (LCFSTermination.next^[n]) = source rate (finiteStateLaw rate μ n) := by
  induction n with
  | zero => exact Measure.map_id
  | succ n ih =>
    have := finiteStateLaw_sfinite hr μ n
    rw [Function.iterate_succ']
    rw [← Measure.map_map LCFSTermination.measurable_next (LCFSTermination.measurable_next.iterate n),
      ih, next_source hr]
    rfl

theorem source_gap_positive {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] : ∀ᵐ sample ∂source rate μ, 0 < sample.2 := by
  have := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (tailLaw rate) := by unfold tailLaw; infer_instance
  exact Measure.quasiMeasurePreserving_snd.ae (QueueInput.expMeasure_ae_pos hr)

theorem ae_all_gaps_positive {rate : ℝ} (hr : 0 < rate)
    (μ : Measure Queue.History) [SFinite μ] :
    ∀ᵐ sample ∂source rate μ, ∀ n : ℕ, 0 < ((LCFSTermination.next^[n]) sample).2 := by
  rw [ae_all_iff]
  intro n
  have := finiteStateLaw_sfinite hr μ n
  have h : ∀ᵐ out ∂(source rate μ).map (LCFSTermination.next^[n]), 0 < out.2 := by
    rw [iterate_source hr μ n]
    exact source_gap_positive hr _
  exact ae_of_ae_map (LCFSTermination.measurable_next.iterate n).aemeasurable h

end ButterflyQueues.LCFSChronologicalRestart
