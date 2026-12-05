module
public import ButterflyQueues.LCFSRebase
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.LCFSStationaryReconstruction
open BilateralRenewal LCFSFiniteReconstruction

theorem departures_phase (gaps : Gaps) (T : ℝ) :
    LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, T)) =
      QuasiReversibleNode.centered T (LCFSCycles.departureProcess (LCFSSourcePaths.records (gaps, 0))) := by
  have hp := LCFSSourcePaths.records_phase gaps 0 T
  rw [zero_add] at hp
  rw [hp, ConcreteLCFSNode.departure_centered]

/-- Under the original equilibrium sampling law, the entire current
residual stack is eventually recovered exactly from future departures. -/
theorem sampling_reconstruction {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ pair ∂PoissonOriginCalibration.samplingLaw rate, ∀ᶠ n : ℕ in atTop,
      windowState (n : ℝ≥0) (LCFSCycles.departureProcess (LCFSSourcePaths.records pair)) =
        LCFSStationaryStack.current pair.1 pair.2 := by
  have hGood : ∀ᵐ gaps ∂EquilibriumExponential.gapProcessLaw rate,
      (∀ i, 0 < (gaps i : ℝ)) ∧
      Tendsto (fun n : ℕ => anchor gaps (n : ℤ)) atTop atTop ∧
      (∀ i : ℤ, ∃ k, LCFSSourcePaths.Clears (anchor gaps) i k) := by
    filter_upwards [EquilibriumExponential.gaps_ae_positive hr,
      EquilibriumExponential.clock_ae_regular hr, LCFSSourcePaths.ae_busyCount_finite hr hRate] with gaps hp hc hb
    exact ⟨hp, hc.2.1, hb⟩
  have hProduct := (Measure.quasiMeasurePreserving_fst
    (μ := EquilibriumExponential.gapProcessLaw rate) (ν := (volume : Measure ℝ))).ae hGood
  have hScaled := Measure.ae_smul_measure (ae_restrict_of_ae hProduct
    (s := CycleStationarity.strip (fun _ => 0) roof)) (rate : ℝ≥0∞)
  filter_upwards [hScaled, LCFSStationaryStack.ae_sampling_stable hr hRate,
    LCFSStateInterior.stationary_interior hr, LCFSStationaryStack.ae_finite_past_representation hr hRate]
    with pair hg hs hi hb
  obtain ⟨i, hBracket, _⟩ := hb 0
  simp only [add_zero] at hBracket
  obtain ⟨M, hM, hReconstruct⟩ := LCFSRebase.eventually_reconstruct_at_bracket pair.1 hg.1 hg.2.1 hs hg.2.2
    pair.2 i hBracket hi
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil M)] with n hn
  rw [departures_phase]
  apply hReconstruct
  have hN : ((Nat.ceil M : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  exact (Nat.le_ceil M).trans hN

def reconstruct (n : ℕ) (observation : LCFSSourcePaths.JointObservation) : LCFSResidualStack.State :=
  windowState (n : ℝ≥0) (ConcreteLCFSNode.departures observation)

theorem measurable_reconstruct (n : ℕ) : Measurable (reconstruct n) :=
  (measurable_windowState _).comp ConcreteLCFSNode.measurable_departures


theorem state_code_injective : Function.Injective (FiniteListSpace.code : LCFSResidualStack.State → ℕ × (ℕ → ℝ≥0)) := by
  intro a b hab
  have hLen := congrArg Prod.fst hab
  change a.length = b.length at hLen
  apply List.ext_getElem hLen
  intro i hi hj
  have hv := congrFun (congrArg Prod.snd hab) i
  simpa only [FiniteListSpace.code, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using hv

theorem measurableSet_state_eq {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → LCFSResidualStack.State} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | f ω = g ω} := by
  simpa only [Function.comp_apply, state_code_injective.eq_iff] using
    measurableSet_eq_fun (FiniteListSpace.measurable_code.comp hf) (FiniteListSpace.measurable_code.comp hg)
theorem measurableSet_reconstruction : MeasurableSet
    {observation : LCFSSourcePaths.JointObservation | ∀ᶠ n : ℕ in atTop,
      reconstruct n observation = ConcreteLCFSNode.state 0 observation} := by
  simp only [Filter.eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro hn
  exact measurableSet_state_eq (measurable_reconstruct n) (ConcreteLCFSNode.measurable_state 0)
/-- Eventual exact full-state reconstruction on the concrete queue's
joint stationary sample space, with its original source-driven law. -/
theorem joint_reconstruction {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) :
    ∀ᵐ observation ∂LCFSSourcePaths.jointLaw rate, ∀ᶠ n : ℕ in atTop,
      reconstruct n observation = ConcreteLCFSNode.state 0 observation := by
  unfold LCFSSourcePaths.jointLaw
  apply (ae_map_iff LCFSSourcePaths.measurable_jointObserve.aemeasurable measurableSet_reconstruction).mpr
  simpa only [reconstruct, ConcreteLCFSNode.departures, ConcreteLCFSNode.state,
    LCFSSourcePaths.jointObserve, LCFSStationaryStack.observe, add_zero, Set.mem_ofPred_eq] using sampling_reconstruction hr hRate
end ButterflyQueues.LCFSStationaryReconstruction
