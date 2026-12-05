module
public import ButterflyQueues.FiniteArrivalSelection
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.PoissonWindowFamily
open BilateralRenewal
variable {k : ℕ}

def selection (a : Fin k → ℝ) (T : Fin k → ℝ≥0) (pair : Gaps × ℝ) (j : Fin k) : Finset ℤ :=
  FiniteArrivalSelection.window (Set.Ioc (a j) (a j + T j)) pair

theorem measurable_selection (a : Fin k → ℝ) (T : Fin k → ℝ≥0) (j : Fin k) :
    Measurable (fun pair => selection a T pair j) :=
  FiniteArrivalSelection.measurable_window _ measurableSet_Ioc

theorem selections_disjoint (a : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (hDisj : Pairwise (fun i j => Disjoint (Set.Ioc (a i) (a i + T i)) (Set.Ioc (a j) (a j + T j))))
    (pair : Gaps × ℝ) : Pairwise (fun i j => Disjoint (selection a T pair i) (selection a T pair j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro n hni hnj
  have hi := ((FiniteArrivalSelection.mem_select_iff _ pair n).mp hni).2
  have hj := ((FiniteArrivalSelection.mem_select_iff _ pair n).mp hnj).2
  exact Set.disjoint_left.mp (hDisj hij) hi hj

theorem count_law {rate : ℝ≥0} (hr : 0 < rate) (a : Fin k → ℝ) (T : Fin k → ℝ≥0) (j : Fin k) :
    HasLaw (fun pair => (selection a T pair j).card) (poissonMeasure (rate * T j))
      (PoissonOriginCalibration.samplingLaw rate) :=
  FiniteArrivalSelection.window_count_law hr (a j) (T j)

theorem counts_independent {rate : ℝ≥0} (hr : 0 < rate) (a : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (hDisj : Pairwise (fun i j => Disjoint (Set.Ioc (a i) (a i + T i)) (Set.Ioc (a j) (a j + T j)))) :
    iIndepFun (fun j pair => (selection a T pair j).card) (PoissonOriginCalibration.samplingLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have := PoissonOriginCalibration.samplingLaw_probability hr
  have hVol (j : Fin k) : (volume (Set.Ioc (a j) (a j + T j))).toNNReal = T j := by
    simp [Real.volume_Ioc]
  have hJoint := SourcePoissonProcess.joint_count_law hr k
    (fun j => Set.Ioc (a j) (a j + T j)) (fun _ => measurableSet_Ioc) hDisj
    (fun _ => by simp [Real.volume_Ioc])
  simp only [PoissonDeparture.jointCountLaw, hVol] at hJoint
  have hPres : MeasurePreserving state (PoissonOriginCalibration.samplingLaw rate)
      (EquilibriumExponential.sourceLaw rate) :=
    ⟨measurable_state, PoissonOriginCalibration.samplingLaw_map_state hr⟩
  have hJointSample := hJoint.comp hPres.hasLaw
  have hm : Measurable (fun pair : Gaps × ℝ => fun j : Fin k =>
      state pair (Set.Ioc (a j) (a j + T j))) :=
    measurable_pi_iff.mpr (fun _ => (Measure.measurable_coe measurableSet_Ioc).comp measurable_state)
  have hENN : iIndepFun (fun j pair => state pair (Set.Ioc (a j) (a j + T j)))
      (PoissonOriginCalibration.samplingLaw rate) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi
      (fun j => (SourceIntervalPoisson.measure_count_law hr (a j) (T j)).comp hPres.hasLaw)
      hm.aemeasurable).mpr hJointSample
  have hNat := hENN.comp (fun _ => fun x : ℝ≥0∞ => ⌊x.toReal⌋₊)
    (fun _ => Nat.measurable_floor.comp measurable_id.ennreal_toReal)
  have hEq : ∀ j, (fun pair : Gaps × ℝ => ⌊(state pair (Set.Ioc (a j) (a j + T j))).toReal⌋₊)
      =ᵐ[PoissonOriginCalibration.samplingLaw rate] fun pair => (selection a T pair j).card := by
    intro j
    filter_upwards [FiniteArrivalSelection.ae_window_finite hr (a j) (a j + T j)] with pair hp
    rw [FiniteArrivalSelection.window_card _ measurableSet_Ioc pair hp,
      ENNReal.toReal_natCast, Nat.floor_natCast]
    rfl
  exact (iIndepFun_congr hEq).mp hNat
end ButterflyQueues.PoissonWindowFamily
