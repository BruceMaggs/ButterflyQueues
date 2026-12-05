module
public import ButterflyQueues.LCFSCycles
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSBusyMean
open LCFSExplorationMoment

/-- Each exploration step can remove at most one pending job. -/
theorem remaining_le_later_add (offspring : ℕ → ℕ) (n k : ℕ) :
    remaining offspring n ≤ remaining offspring (n + k) + k := by
  have hStep (j : ℕ) : remaining offspring j ≤ remaining offspring (j + 1) + 1 := by
    rw [remaining]
    split_ifs <;> omega
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hStep (n + k)
    rw [show n + (k + 1) = n + k + 1 by omega]
    omega

theorem remaining_le_stop (offspring : ℕ → ℕ) (h : LCFSOffspring.Finite offspring) (n : ℕ) :
    remaining offspring n ≤ LCFSOffspring.stop offspring := by
  by_cases hn : n ≤ LCFSOffspring.stop offspring
  · have hBound := remaining_le_later_add offspring n (LCFSOffspring.stop offspring - n)
    rw [show n + (LCFSOffspring.stop offspring - n) = LCFSOffspring.stop offspring by omega,
      remaining_after_stop offspring h _ le_rfl] at hBound
    omega
  · rw [remaining_after_stop offspring h n (by omega)]
    exact Nat.zero_le _

/-- Exact mean, strengthening the earlier integrability and upper bound.
The domination is by the integrable total exploration size itself. -/
theorem stop_mean (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    (∫ sample : Sample, (LCFSOffspring.stop (coordinates sample) : ℝ)
      ∂QueueInput.inputLaw (poissonMeasure rate)) = 1 / (1 - (rate : ℝ)) := by
  let μ := QueueInput.inputLaw (poissonMeasure rate)
  let total := fun sample : Sample => (LCFSOffspring.stop (coordinates sample) : ℝ)
  have hInt : Integrable total μ := stop_integrable rate hRate
  have hFinite : ∀ᵐ sample ∂μ, LCFSOffspring.Finite (coordinates sample) := LCFSOffspring.ae_finite rate hRate
  have hRemaining : Tendsto (fun n => ∫ sample : Sample,
      (remaining (coordinates sample) n : ℝ) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence total
      (fun n => (remaining_integrable_and_balance rate n).1.aestronglyMeasurable) hInt
      (fun n => hFinite.mono (fun sample hs => by
        rw [Real.norm_natCast]
        change (remaining (coordinates sample) n : ℝ) ≤ (LCFSOffspring.stop (coordinates sample) : ℝ)
        exact_mod_cast remaining_le_stop _ hs n))
      (f := fun _ => (0 : ℝ)) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [hFinite] with sample hs
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (LCFSOffspring.stop (coordinates sample))] with n hn
      simp only [remaining_after_stop _ hs n hn, Nat.cast_zero]
  have hServed : Tendsto (fun n => ∫ sample : Sample, served (coordinates sample) n ∂μ)
      atTop (𝓝 (∫ sample, total sample ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence total
      (F := fun (n : ℕ) (sample : Sample) => served (coordinates sample) n) (f := total)
      (fun n => ((measurable_served n).comp measurable_coordinates).aestronglyMeasurable) hInt
    · intro n
      filter_upwards [hFinite] with sample hs
      change ‖served (coordinates sample) n‖ ≤ (LCFSOffspring.stop (coordinates sample) : ℝ)
      rw [served_eq_min _ hs, Real.norm_natCast]
      exact_mod_cast min_le_right n (LCFSOffspring.stop (coordinates sample))
    · filter_upwards [hFinite] with sample hs
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (LCFSOffspring.stop (coordinates sample))] with n hn
      change (LCFSOffspring.stop (coordinates sample) : ℝ) = served (coordinates sample) n
      rw [served_eq_min _ hs, min_eq_right hn]
  have hBalance (n : ℕ) : (∫ sample : Sample, (remaining (coordinates sample) n : ℝ) ∂μ) +
      (1 - (rate : ℝ)) * (∫ sample : Sample, served (coordinates sample) n ∂μ) = 1 := by
    change _ + _ * (∫ sample : Sample, ∑ k ∈ Finset.range n, active (coordinates sample) k ∂μ) = 1
    rw [integral_finsetSum _ (fun k _ => active_integrable rate k)]
    exact (remaining_integrable_and_balance rate n).2
  have hLimit := hRemaining.add (hServed.const_mul (1 - (rate : ℝ)))
  have hEquation : (1 - (rate : ℝ)) * (∫ sample, total sample ∂μ) = 1 := by
    have hConstant : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
        (𝓝 (0 + (1 - (rate : ℝ)) * ∫ sample, total sample ∂μ)) :=
      hLimit.congr' (Eventually.of_forall hBalance)
    simpa only [zero_add] using (tendsto_nhds_unique hConstant tendsto_const_nhds)
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr hRate))).mpr
  simpa only [mul_comm] using hEquation

theorem integral_of_preserving {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ} (h : MeasurePreserving f μ ν)
    {g : Ξ → ℝ} (hg : Measurable g) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  calc
    _ = ∫ y, g y ∂μ.map f := (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

theorem duration_mean (rate : ℝ≥0) (hRate : (rate : ℝ) < 1) :
    (∫ trace : LCFSBusyLaw.Trace, (trace.1 : ℝ) ∂LCFSBusyLaw.traceLaw rate) = 1 / (1 - (rate : ℝ)) := by
  have hDuration : Measurable (fun trace : LCFSBusyLaw.Trace => (trace.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst
  have hObserve : MeasurePreserving LCFSBusyLaw.observe (LCFSBusyLaw.law rate) (LCFSBusyLaw.traceLaw rate) :=
    ⟨LCFSBusyLaw.measurable_observe, rfl⟩
  have hStopMeas : Measurable (fun sample : Sample => (LCFSOffspring.stop (coordinates sample) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (LCFSOffspring.measurable_stop.comp measurable_coordinates)
  have hProjection : MeasurePreserving (Prod.fst : LCFSBusyLaw.Sample → Sample)
      (LCFSBusyLaw.law rate) (QueueInput.inputLaw (poissonMeasure rate)) := measurePreserving_fst
  have hFinite := hProjection.quasiMeasurePreserving.ae (LCFSOffspring.ae_finite rate hRate)
  calc
    _ = ∫ sample : LCFSBusyLaw.Sample, ((LCFSBusyLaw.observe sample).1 : ℝ) ∂LCFSBusyLaw.law rate :=
      (integral_of_preserving hObserve hDuration).symm
    _ = ∫ sample : LCFSBusyLaw.Sample, (LCFSOffspring.stop (coordinates sample.1) : ℝ) ∂LCFSBusyLaw.law rate := by
      apply integral_congr_ae
      filter_upwards [hFinite] with sample hs
      change LCFSOffspring.Finite (coordinates sample.1) at hs
      exact congrArg (fun n : ℕ => (n : ℝ)) (LCFSDecode.tree_count _ _ hs)
    _ = _ := (integral_of_preserving hProjection hStopMeas).trans (stop_mean rate hRate)

theorem roof_mean {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (∫ data : LCFSCycles.Base, LCFSCycles.roof data ∂LCFSCycles.baseLaw rate) =
      (rate : ℝ)⁻¹ + 1 / (1 - (rate : ℝ)) := by
  have hIdleInt (i : ℤ) : Integrable (fun data : LCFSCycles.Base => (data.2 i : ℝ)) (LCFSCycles.baseLaw rate) :=
    (LCFSCycles.idle_preserving hr i).integrable_comp_of_integrable
    (EquilibriumExponential.gapMeasure_integrable hr)
  have hBusyInt : Integrable (fun data : LCFSCycles.Base => ((data.1 0).1 : ℝ)) (LCFSCycles.baseLaw rate) :=
    (LCFSCycles.busy_preserving hr 0).integrable_comp_of_integrable
    (LCFSBusyLaw.duration_integrable rate hRate)
  have hIdleMean (i : ℤ) :
      (∫ data : LCFSCycles.Base, (data.2 i : ℝ) ∂LCFSCycles.baseLaw rate) = (rate : ℝ)⁻¹ :=
    (integral_of_preserving (LCFSCycles.idle_preserving hr i) measurable_coe_nnreal_real).trans
      (EquilibriumExponential.gapMeasure_mean hr)
  have hBusyMean :
      (∫ data : LCFSCycles.Base, ((data.1 0).1 : ℝ) ∂LCFSCycles.baseLaw rate) = 1 / (1 - (rate : ℝ)) :=
    (integral_of_preserving (LCFSCycles.busy_preserving hr 0)
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst)).trans (duration_mean rate hRate)
  have hRoof : LCFSCycles.roof = fun data : LCFSCycles.Base =>
      (data.2 (-1) : ℝ) / 2 + (data.2 0 : ℝ) / 2 + ((data.1 0).1 : ℝ) := by
    funext data
    simp only [LCFSCycles.roof, LCFSCycles.gaps, zero_sub,
      NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast]
    ring
  have hIdleSum : Integrable (fun data : LCFSCycles.Base => (data.2 (-1) : ℝ) / 2 + (data.2 0 : ℝ) / 2)
      (LCFSCycles.baseLaw rate) := ((hIdleInt (-1)).div_const 2).add ((hIdleInt 0).div_const 2)
  rw [hRoof, integral_add hIdleSum hBusyInt,
    integral_add ((hIdleInt (-1)).div_const 2) ((hIdleInt 0).div_const 2),
    integral_div, integral_div, hIdleMean, hIdleMean, hBusyMean]
  ring

/-- The frequency used in the stationary busy/idle occupation law is the
busy-period start intensity rate * (1-rate), with no unknown normalizer. -/
theorem frequency_coe {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    (LCFSCycles.frequency rate : ℝ) = (rate : ℝ) * (1 - (rate : ℝ)) := by
  rw [LCFSCycles.frequency, Real.coe_toNNReal _
    (inv_nonneg.mpr (LCFSCycles.roof_mean_positive hr hRate).le), roof_mean hr hRate]
  have hRateNe : (rate : ℝ) ≠ 0 := ne_of_gt hr
  have hSpareNe : 1 - (rate : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hRate)
  field_simp
  ring

end ButterflyQueues.LCFSBusyMean
