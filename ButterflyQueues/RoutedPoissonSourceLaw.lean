module
public import ButterflyQueues.RoutedPoissonMeasureCounts
public import ButterflyQueues.PoissonSourceFamilyCounts
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal
noncomputable section
namespace ButterflyQueues.RoutedPoissonSourceLaw

def portRate (rate : ℝ≥0) (p : unitInterval) (port : Bool) : ℝ≥0 :=
  PoissonColourCounts.colourRate rate (bernoulliMeasure true false p) port

def ports (pair : StationaryFirstLevel.Sample × ℝ) (port : Bool) : Measure ℝ :=
  RoutedPoissonWindows.input port pair

theorem measurable_ports : Measurable ports :=
  measurable_pi_iff.mpr RoutedPoissonWindows.measurable_input

/-- The two actual locally routed Poisson inputs have the full joint
law of independent Poisson source measures. This includes p=0 and p=1,
with genuine empty point measures at every zero-rate port. -/
theorem joint_law {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    (FirstLevelDepartureStreams.samplingLaw rate p).map ports =
      Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  apply GridCountRefinement.source_law_eq _ (portRate rate p)
  intro k a b hLe hDisj
  let T (j : Fin k) := Real.toNNReal (b j - a j)
  have hEnd (j : Fin k) : a j + (T j : ℝ) = b j := by
    rw [show (T j : ℝ) = b j - a j from Real.coe_toNNReal _ (sub_nonneg.mpr (hLe j))]
    ring
  have hDisj' : Pairwise (fun i j =>
      Disjoint (Set.Ioc (a i) (a i + T i)) (Set.Ioc (a j) (a j + T j))) := by
    simpa only [hEnd] using hDisj
  have hFunction : GridCountRefinement.counts a b ∘ ports =
      RoutedPoissonMeasureCounts.counts a T := by
    funext pair index
    change RoutedPoissonWindows.input index.2 pair (Set.Ioc (a index.1) (b index.1)) =
      RoutedPoissonWindows.input index.2 pair (Set.Ioc (a index.1) (a index.1 + T index.1))
    rw [hEnd]
  rw [Measure.map_map (GridCountRefinement.measurable_counts a b) measurable_ports,
    hFunction, RoutedPoissonMeasureCounts.joint_law hr p a T hDisj',
    PoissonSourceFamilyCounts.joint_law (portRate rate p) a b hDisj]
  have hVol (j : Fin k) : (volume (Set.Ioc (a j) (b j))).toNNReal = T j := by
    simp [Real.volume_Ioc, ENNReal.ofReal, T]
  congr 1
  funext index
  have hRate : PoissonColourCounts.colourRate (rate * T index.1) (bernoulliMeasure true false p) index.2 =
      portRate rate p index.2 * (volume (Set.Ioc (a index.1) (b index.1))).toNNReal := by
    rw [hVol]
    simp only [portRate, PoissonColourCounts.colourRate]
    ring
  rw [hRate]

theorem preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    MeasurePreserving ports (FirstLevelDepartureStreams.samplingLaw rate p)
      (Measure.infinitePi (fun port => EquilibriumExponential.sourceLaw (portRate rate p port))) :=
  ⟨measurable_ports, joint_law hr p⟩

theorem input_preserving {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    MeasurePreserving (RoutedPoissonWindows.input port) (FirstLevelDepartureStreams.samplingLaw rate p)
      (EquilibriumExponential.sourceLaw (portRate rate p port)) := by
  letI : ∀ port, IsProbabilityMeasure (EquilibriumExponential.sourceLaw (portRate rate p port)) :=
    fun port => EquilibriumExponential.sourceLaw_probability _
  exact (measurePreserving_eval_infinitePi _ port).comp (preserving hr p)

theorem independent_ports {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    iIndepFun RoutedPoissonWindows.input (FirstLevelDepartureStreams.samplingLaw rate p) := by
  have := FirstLevelDepartureStreams.samplingLaw_probability hr p
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi (fun port => (input_preserving hr p port).hasLaw)
    measurable_ports.aemeasurable).mpr (preserving hr p).hasLaw

theorem poisson_input {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    PoissonDeparture.IsPoisson (RoutedPoissonWindows.input port) (portRate rate p port)
      (FirstLevelDepartureStreams.samplingLaw rate p) :=
  (SourcePoissonProcess.isPoisson _).precomp _ (input_preserving hr p port)
end ButterflyQueues.RoutedPoissonSourceLaw
