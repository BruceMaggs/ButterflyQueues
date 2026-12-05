module
public import ButterflyQueues.ExponentialRestart
public import ButterflyQueues.LCFSPastReset

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSClockRestart
open LCFSResidualStack

def serviceThreshold (stack : State) : ℝ := (stack[0]?.getD 0 : ℝ≥0)

theorem measurable_serviceThreshold : Measurable serviceThreshold :=
  measurable_coe_nnreal_real.comp (FiniteListSpace.measurable_getD 0)

theorem serviceThreshold_nonneg (stack : State) : 0 ≤ serviceThreshold stack := NNReal.coe_nonneg _

theorem serve_to_completion (stack : State) (hPositive : ∀ r ∈ stack, 0 < r) :
    serve (Real.toNNReal (serviceThreshold stack)) stack = stack.drop 1 := by
  cases stack with
  | nil => rfl
  | cons r rest =>
    have hRest : ∀ s ∈ rest, 0 < s := fun s hs => hPositive s (List.mem_cons_of_mem _ hs)
    simp only [serviceThreshold, List.getElem?_cons_zero, Option.getD_some,
      Real.toNNReal_coe, serve, le_refl, ↓reduceIte, tsub_self,
      List.drop_succ_cons, List.drop_zero]
    exact LCFSPastReset.serve_zero_of_positive hRest

theorem conditional_completion_restart {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure State) (ν : Measure Ξ) [SFinite μ] [IsProbabilityMeasure ν]
    {rate : ℝ} (hr : 0 < rate) :
    (ProbabilityTheory.cond ((μ.prod ν).prod (expMeasure rate))
      (ExponentialRestart.survive (serviceThreshold ∘ Prod.fst))).map
        (fun pair : (State × Ξ) × ℝ => ((pair.1.1.drop 1, pair.1.2), pair.2 - serviceThreshold pair.1.1)) =
      (((ProbabilityTheory.cond (μ.withDensity (ExponentialRestart.weight rate serviceThreshold)) Set.univ).map
        (List.drop 1)).prod ν).prod (expMeasure rate) :=
  ExponentialRestart.conditional_update_with_tail μ ν hr serviceThreshold measurable_serviceThreshold
    serviceThreshold_nonneg (List.drop 1) (FiniteListSpace.measurable_drop 1)

/-- Exposing the next unused iid innovation leaves an independent iid
tail. The innovation space need not be countable or numeric. -/
theorem head_tail_preserving {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun sample : ℕ → E => (sample 0, fun k : ℕ => sample (k + 1)))
      (Measure.infinitePi (fun _ : ℕ => ν)) (ν.prod (Measure.infinitePi (fun _ : ℕ => ν))) := by
  have hAll : iIndepFun (fun i : ℕ => fun sample : ℕ → E => sample i)
      (Measure.infinitePi (fun _ : ℕ => ν)) := iIndepFun_infinitePi (fun _ => measurable_id)
  have hDisjoint : Disjoint {i : ℕ | i = 0} {i : ℕ | i ≠ 0} := by
    exact Set.disjoint_left.mpr (fun i hi hj => hj hi)
  have hGroups := hAll.indepFun_set {i : ℕ | i = 0} {i : ℕ | i ≠ 0} hDisjoint
    (fun i => measurable_pi_apply i)
  have hIndep : IndepFun (fun sample : ℕ → E => sample 0)
      (fun sample : ℕ → E => fun k : ℕ => sample (k + 1)) (Measure.infinitePi (fun _ : ℕ => ν)) :=
    hGroups.comp (measurable_pi_apply (⟨0, rfl⟩ : {i : ℕ // i = 0}))
      (measurable_pi_iff.mpr (fun k => measurable_pi_apply (⟨k + 1, by omega⟩ : {i : ℕ // i ≠ 0})))
  have hHead := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 0).map_eq
  have hTail : (Measure.infinitePi (fun _ : ℕ => ν)).map (fun sample => fun k : ℕ => sample (k + 1)) =
      Measure.infinitePi (fun _ : ℕ => ν) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (fun a b h => by omega)
  refine ⟨(measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr (fun k => measurable_pi_apply (k + 1))), ?_⟩
  have h := hIndep.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.mpr (fun k => measurable_pi_apply (k + 1))).aemeasurable
  rw [hHead, hTail] at h
  exact h

/-- After an arrival has used its gap, an arbitrary measurable update of
the observed history is independent of both the newly exposed exponential
clock and the whole still-unused gap sequence. The past law may already
be a conditional law of earlier events. -/
theorem arrival_restart {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) [SFinite μ] {rate : ℝ} (hr : 0 < rate)
    (update : Ω → Γ) (hu : Measurable update) :
    (μ.prod (Measure.infinitePi (fun _ : ℕ => expMeasure rate))).map
      (fun pair : Ω × (ℕ → ℝ) => (update pair.1, (pair.2 0, fun k : ℕ => pair.2 (k + 1)))) =
      (μ.map update).prod ((expMeasure rate).prod (Measure.infinitePi (fun _ : ℕ => expMeasure rate))) := by
  have := isProbabilityMeasure_expMeasure hr
  have hUpdate : MeasurePreserving update μ (μ.map update) := ⟨hu, rfl⟩
  have hMap := hUpdate.prod (head_tail_preserving (expMeasure rate))
  exact hMap.map_eq

theorem cond_prod_left {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [SFinite μ] [IsProbabilityMeasure ν] (s : Set Ω) :
    ProbabilityTheory.cond (μ.prod ν) (s ×ˢ Set.univ) = (ProbabilityTheory.cond μ s).prod ν := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.prod_prod, show ν Set.univ = 1 from measure_univ,
    mul_one, Measure.prod_smul_left]

def preemption : Set (State × ℝ) := {pair | pair.2 < serviceThreshold pair.1}
def arrivalUpdate (pair : State × ℝ) : State := arrive (Real.toNNReal pair.2) pair.1

theorem measurableSet_preemption : MeasurableSet preemption :=
  measurableSet_lt measurable_snd (measurable_serviceThreshold.comp measurable_fst)

theorem measurable_arrivalUpdate : Measurable arrivalUpdate :=
  measurable_arrive.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

/-- The genuine arrival-conditioned input, before revealing the next
unused gap. Conditioning changes the old state/used-gap law, while the
entire future iid stream stays independent. Exposing its first coordinate
then gives the next independent exponential clock and an iid tail. -/
theorem conditional_preemption_restart (μ : Measure State) [SFinite μ] {rate : ℝ} (hr : 0 < rate) :
    (ProbabilityTheory.cond ((μ.prod (expMeasure rate)).prod
      (Measure.infinitePi (fun _ : ℕ => expMeasure rate))) (preemption ×ˢ Set.univ)).map
      (fun pair : (State × ℝ) × (ℕ → ℝ) =>
        (arrivalUpdate pair.1, (pair.2 0, fun k : ℕ => pair.2 (k + 1)))) =
      ((ProbabilityTheory.cond (μ.prod (expMeasure rate)) preemption).map arrivalUpdate).prod
        ((expMeasure rate).prod (Measure.infinitePi (fun _ : ℕ => expMeasure rate))) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [cond_prod_left]
  exact arrival_restart _ hr arrivalUpdate measurable_arrivalUpdate

theorem preemption_stack {stack : State} {gap : ℝ} (hg : 0 ≤ gap)
    (hBefore : gap < serviceThreshold stack) :
    arrivalUpdate (stack, gap) = 1 :: (stack[0]?.getD 0 - Real.toNNReal gap) :: stack.drop 1 := by
  cases stack with
  | nil =>
    have h : serviceThreshold [] = 0 := rfl
    rw [h] at hBefore
    linarith
  | cons r rest =>
    have hGap : Real.toNNReal gap < r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hg]
      exact hBefore
    simp only [arrivalUpdate, arrive, serve, not_le.mpr hGap, ↓reduceIte,
      List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons, List.drop_zero]

end ButterflyQueues.LCFSClockRestart
