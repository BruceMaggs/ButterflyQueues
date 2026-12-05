module
public import ButterflyQueues.LCFSArrivalReplay
public import ButterflyQueues.LCFSFutureInput

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ButterflyQueues.FiniteListSpace
noncomputable section

namespace ButterflyQueues.LCFSStateInterior
open LCFSResidualStack LCFSRegularTrace BilateralRenewal ExponentialStationaryGenerator

theorem interior_iff (stack : State) : Interior stack ↔
    ∀ n : ℕ, n < stack.length → 0 < stack[n]?.getD 0 ∧ stack[n]?.getD 0 < 1 := by
  constructor
  · intro h n hn
    simpa only [List.getElem?_eq_getElem hn, Option.getD_some] using h stack[n] (List.getElem_mem hn)
  · intro h r hr
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [List.getElem?_eq_getElem hn, Option.getD_some] using h n hn

theorem measurableSet_interior : MeasurableSet {stack : State | Interior stack} := by
  have hEq : {stack : State | Interior stack} = ⋂ n : ℕ,
      {stack | n < stack.length}ᶜ ∪
        ({stack | 0 < stack[n]?.getD 0} ∩ {stack | stack[n]?.getD 0 < 1}) := by
    ext stack
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    rw [interior_iff]
    exact forall_congr' (fun _ => imp_iff_not_or)
  rw [hEq]
  exact MeasurableSet.iInter (fun n =>
    (measurableSet_lt measurable_const FiniteListSpace.measurable_length).compl.union
      ((measurableSet_lt measurable_const (FiniteListSpace.measurable_getD n)).inter
        (measurableSet_lt (FiniteListSpace.measurable_getD n) measurable_const)))

/-- Every finite-past post-arrival stack has strict interior suspended
jobs when the arrival epochs are strictly increasing. -/
theorem stack_boundary (arrival : ℤ → ℝ) (hStrict : StrictMono arrival) (i : ℤ) :
    Boundary (LCFSPastReset.stack arrival i) := by
  unfold LCFSPastReset.stack
  have hGaps (n : ℕ) : 0 < LCFSPastReset.gapsFrom arrival
      (i - (LCFSPastReset.distance arrival i : ℤ)) n := by
    apply Real.toNNReal_pos.mpr
    exact sub_pos.mpr (hStrict (by omega))
  obtain ⟨_, _, hBoundary, _⟩ := LCFSRegularTrace.run_trace [1]
    (show Boundary [1] from ⟨le_rfl, by simp [Interior]⟩) _ hGaps
    (LCFSPastReset.distance arrival i)
  exact hBoundary

theorem current_interior {gaps : Gaps} (hStrict : StrictMono (anchor gaps)) {time : ℝ} {i : ℤ}
    (hi : LCFSStationaryStack.Bracket gaps time i) (hTime : anchor gaps i < time) :
    Interior (LCFSStationaryStack.current gaps time) := by
  rw [LCFSStationaryStack.current_eq hi]
  exact (stack_boundary (anchor gaps) hStrict i).serve_interior (Real.toNNReal_pos.mpr (sub_pos.mpr hTime))

/-- The iid generator places the observation cut strictly inside an
arrival gap, yielding a full strict-interior residual stack. -/
theorem generator_interior (array : Gaps) (hPositive : ∀ i, 0 < (array i : ℝ)) :
    Interior (LCFSStationaryStack.current (sample array).1 (sample array).2) := by
  have hGaps (i : ℤ) : 0 < ((sample array).1 i : ℝ) := by
    by_cases hi : i = 0
    · subst i
      rw [sample_gap_zero, NNReal.coe_add]
      linarith [hPositive 0, hPositive 1]
    · rw [sample_gap_nonzero array i hi]
      exact hPositive _
  have hStrict : StrictMono (anchor (sample array).1) := strictMono_int_of_lt_succ (fun i => by
    rw [anchor_succ]
    exact lt_add_of_pos_right _ (hGaps i))
  apply current_interior hStrict (i := 0)
  · constructor
    · rw [anchor_zero, sample_phase]
      exact (hPositive 0).le
    · have hOne : anchor (sample array).1 1 = ((sample array).1 0 : ℝ) := by
        simpa only [zero_add, anchor_zero] using anchor_succ (sample array).1 0
      rw [show (0 : ℤ) + 1 = 1 by omega, hOne, sample_gap_zero, sample_phase, NNReal.coe_add]
      linarith [hPositive 1]
  · rw [anchor_zero, sample_phase]
    exact hPositive 0

/-- The actual stationary stack has all residuals strictly between zero
and one almost surely. No stability or invariant-stack-law axiom is used. -/
theorem stationary_interior {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate,
      Interior (LCFSStationaryStack.current pair.1 pair.2) := by
  have hMeas : MeasurableSet {pair : Gaps × ℝ | Interior (LCFSStationaryStack.current pair.1 pair.2)} :=
    measurableSet_interior.preimage LCFSStationaryStack.measurable_current
  have hAE : ∀ᵐ array ∂EquilibriumExponential.gapProcessLaw rate,
      Interior (LCFSStationaryStack.current (sample array).1 (sample array).2) := by
    filter_upwards [EquilibriumExponential.gaps_ae_positive hr] with array hp
    exact generator_interior array hp
  rw [← (sample_preserving hr).map_eq]
  exact (ae_map_iff measurable_sample.aemeasurable hMeas).mpr hAE

/-- Full-state interior regularity on the concrete queue's joint sample
space, ready for applying finite-trace uniqueness at the stationary cut. -/
theorem joint_interior {rate : ℝ≥0} (hr : 0 < rate) :
    ∀ᵐ observation ∂LCFSSourcePaths.jointLaw rate, Interior (observation.2 0) := by
  unfold LCFSSourcePaths.jointLaw
  apply (ae_map_iff LCFSSourcePaths.measurable_jointObserve.aemeasurable
    (measurableSet_interior.preimage ((measurable_pi_apply (0 : ℝ)).comp measurable_snd))).mpr
  simpa only [LCFSSourcePaths.jointObserve, LCFSStationaryStack.observe, add_zero, Function.comp_apply, Set.mem_ofPred_eq] using stationary_interior hr

end ButterflyQueues.LCFSStateInterior
