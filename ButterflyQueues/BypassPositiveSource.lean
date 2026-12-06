module
public import ButterflyQueues.BypassPoissonBoundary
public import ButterflyQueues.PoissonFutureCounts
public import ButterflyQueues.BypassFiniteStationaryCoupling
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.BypassPositiveSource
open Butterfly TwoSidedMerge TailCoupling RoutedQueueRestriction FiniteCountingWindows

theorem positive_points (a : Stream) :
    natMeasure (positive a) = (countingMeasure a).restrict (Ioi 0) := by
  symm
  rw [countingMeasure, Measure.restrict_sum _ measurableSet_Ioi]
  rw [← Measure.sum_comp_equiv (Equiv.addLeft (timeCut a.time 0))
    (fun i : ℤ => (Measure.dirac (a.time i)).restrict (Ioi 0))]
  rw [LCFSEmptyRoot.sum_int_of_negative_zero _ (fun i hi => ?_)]
  · unfold natMeasure
    apply congrArg Measure.sum
    funext n
    change (Measure.dirac (a.time (timeCut a.time 0 + (n : ℤ)))).restrict (Ioi 0) =
      Measure.dirac (positive a n)
    rw [restrict_dirac' measurableSet_Ioi]
    have hp : 0 < a.time (timeCut a.time 0 + (n : ℤ)) := (timeCut_spec a 0 _).mpr (by omega)
    simp only [mem_Ioi, hp, ite_true]
    rfl
  · change (Measure.dirac (a.time (timeCut a.time 0 + i))).restrict (Ioi 0) = 0
    rw [restrict_dirac' measurableSet_Ioi]
    have hn : ¬0 < a.time (timeCut a.time 0 + i) :=
      fun h => by have := (timeCut_spec a 0 _).mp h; omega
    simp only [mem_Ioi, hn, ite_false]

theorem positive_eq_of_points (a : Stream) (μ : Measure ℝ)
    (hPoints : countingMeasure a = μ)
    (hPoisson : natMeasure (PoissonFutureStream.stream μ) = μ.restrict (Ioi 0)) :
    positive a = PoissonFutureStream.stream μ := by
  apply OrderedNatPoints.eq_of_points_eq
    (fun i j hij => a.ordered (by omega)) (PoissonFutureStream.monotone μ)
  change natMeasure (positive a) = natMeasure (PoissonFutureStream.stream μ)
  rw [positive_points, hPoints, hPoisson]

variable {d : ℕ} {rate : NNReal} {p : unitInterval}

def external (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (stage : Fin d) (sample : BypassPoissonBoundary.Sample d) : Inputs d :=
  fun v => positive (StationaryButterflyStep.merged (BypassPoissonBoundary.input d hr hp hp') stage sample v)

theorem measurable_external (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (stage : Fin d) :
    Measurable (external hr hp hp' stage) := by
  apply measurable_pi_iff.mpr
  intro v
  apply measurable_pi_iff.mpr
  intro n
  exact BilateralSelection.measurable_integer_eval _
    (StationaryButterflyStep.measurable_merged (BypassPoissonBoundary.input d hr hp hp') stage v)
    _ ((measurable_timeCut _
      (StationaryButterflyStep.measurable_merged (BypassPoissonBoundary.input d hr hp hp') stage v) 0).add_const (n : ℤ))

theorem external_eq (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (stage : Fin d) :
    ∀ᵐ sample ∂BypassPoissonBoundary.law d rate p,
      external hr hp hp' stage sample = fun v => PoissonFutureStream.stream
        (ButterflyPoissonMerges.merge stage (BypassPoissonBoundary.ports sample) v) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hm : MeasurePreserving (fun sample => ButterflyPoissonMerges.merge stage (BypassPoissonBoundary.ports sample))
      (BypassPoissonBoundary.law d rate p)
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) :=
    ⟨(ButterflyPoissonMerges.measurable_merge stage).comp BypassPoissonBoundary.measurable_ports,
      BypassPoissonBoundary.external_joint_law d hr hp hp' stage⟩
  have hg : ∀ᵐ sample ∂BypassPoissonBoundary.law d rate p, ∀ v,
      natMeasure (PoissonFutureStream.stream
        (ButterflyPoissonMerges.merge stage (BypassPoissonBoundary.ports sample) v)) =
      (ButterflyPoissonMerges.merge stage (BypassPoissonBoundary.ports sample) v).restrict (Ioi 0) := by
    rw [ae_all_iff]
    intro v
    exact ((measurePreserving_eval_infinitePi _ v).comp hm).quasiMeasurePreserving.ae
      (PoissonFutureCounts.ae_points hr)
  filter_upwards [hg] with sample hs
  funext v
  exact positive_eq_of_points _ _ (BypassPoissonBoundary.external_eq d hr hp hp' stage sample v) (hs v)

/-- The cropped stationary boundary has the actual independent Poisson
future-stream law, not just the correct marginal rates. -/
theorem external_preserving (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (stage : Fin d) :
    MeasurePreserving (external hr hp hp' stage) (BypassPoissonBoundary.law d rate p)
      (Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate)) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  have hm : MeasurePreserving (fun sample => ButterflyPoissonMerges.merge stage (BypassPoissonBoundary.ports sample))
      (BypassPoissonBoundary.law d rate p)
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate)) :=
    ⟨(ButterflyPoissonMerges.measurable_merge stage).comp BypassPoissonBoundary.measurable_ports,
      BypassPoissonBoundary.external_joint_law d hr hp hp' stage⟩
  have hs : MeasurePreserving (fun points : Address d → Measure ℝ =>
      fun v => PoissonFutureStream.stream (points v))
      (Measure.infinitePi (fun _ : Address d => EquilibriumExponential.sourceLaw rate))
      (Measure.infinitePi (fun _ : Address d => LCFSBoundaryRouting.futureLaw rate)) := by
    refine ⟨measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun n =>
      (PoissonFutureStream.measurable_stream n).comp (measurable_pi_apply v))), ?_⟩
    exact Measure.infinitePi_map_pi _ (fun _ => measurable_pi_iff.mpr PoissonFutureStream.measurable_stream)
  refine ⟨measurable_external hr hp hp' stage, ?_⟩
  exact (Measure.map_congr (external_eq hr hp hp' stage)).trans (hs.comp hm).map_eq

end ButterflyQueues.BypassPositiveSource
