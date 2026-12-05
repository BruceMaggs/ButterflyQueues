module
public import ButterflyQueues.OrdinaryBlockPathLaw
public import ButterflyQueues.StationaryPrefixRecurrence
public import ButterflyQueues.ButterflyPopulationSums
set_option maxHeartbeats 1500000
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.StationaryBlockMeans
open Butterfly ButterflyDecomposition TailCoupling ClippedPopulation PoissonFifoLimits
open StationaryPrefixRecurrence

theorem futureLaw_probability (rate : NNReal) : IsProbabilityMeasure (LCFSBoundaryRouting.futureLaw rate) := by
  have := EquilibriumExponential.sourceLaw_probability rate
  unfold LCFSBoundaryRouting.futureLaw
  infer_instance

/-- The constructed stationary system restricted to an initial block
has the stationary expectation law of the smaller butterfly. -/
theorem test_integral_eq (r q : ℕ) (h : 0 + (q + 1) ≤ r + 1) (fixed : Component (r + 1) 0 (q + 1))
    {rate : NNReal} {p : unitInterval} (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (φ : Cube (q + 1) → ℝ) (hφ : Measurable φ) (K : ℝ) (hBound : ∀ state, ‖φ state‖ ≤ K) :
    (∫ sample, φ (OrdinaryBlockPathLaw.cube h fixed
      (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad r (by omega)).reference.base.measure) =
    ∫ sample, φ (view ((NativeFifoHistory.model (d := q + 1) hr hp hp' hLoad q (by omega)).reference.state 0 sample))
      ∂(NativeFifoHistory.model hr hp hp' hLoad q (by omega)).reference.base.measure := by
  have := futureLaw_probability rate
  have hIdent : IdentDistrib
      (OrdinaryBlockPathLaw.projection h fixed ∘ LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty))
      (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty))
      ((Measure.infinitePi (fun _ : Address (r + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (r + 1) p))
      ((Measure.infinitePi (fun _ : Address (q + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (q + 1) p)) :=
    ⟨((OrdinaryBlockPathLaw.measurable_projection h fixed).comp
      (LCFSBoundaryStateLaw.measurable_ordinary _)).aemeasurable,
      (LCFSBoundaryStateLaw.measurable_ordinary _).aemeasurable,
      OrdinaryBlockPathLaw.path_law h fixed (LCFSBoundaryRouting.futureLaw rate) p⟩
  have hBig := PoissonFifoLimits.observation_limit r hr hp hp' hLoad (φ ∘ OrdinaryBlockPathLaw.cube h fixed)
    (hφ.comp (OrdinaryBlockPathLaw.measurable_cube h fixed)) K (fun _ => hBound _)
  have hSmall := PoissonFifoLimits.observation_limit q hr hp hp' hLoad φ hφ K hBound
  have hSeq (j : ℕ) := (hIdent.comp (hφ.comp (measurable_pi_apply (j : ℝ)))).integral_eq
  simp only [Function.comp_def, OrdinaryBlockPathLaw.projection, OrdinaryBlockPathLaw.cube] at hSeq hBig
  have hSame := hBig.congr' (Eventually.of_forall hSeq)
  exact tendsto_nhds_unique hSame hSmall

theorem block_mean_eq (r q : ℕ) (h : 0 + (q + 1) ≤ r + 1) (fixed : Component (r + 1) 0 (q + 1))
    {rate : NNReal} {p : unitInterval} (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ q + 1) :
    (∫⁻ sample, population n hn (OrdinaryBlockPathLaw.cube h fixed
      (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad r (by omega)).reference.base.measure) =
        mean q hr hp hp' hLoad n hn := by
  have hBig : Measurable (fun sample => population n hn (OrdinaryBlockPathLaw.cube h fixed
      (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample)))) :=
    (measurable_population n hn).comp ((OrdinaryBlockPathLaw.measurable_cube h fixed).comp
      (measurable_view.comp (JointStationaryNetwork.measurable_state _ 0)))
  rw [mean, mean_eq_iSup_clip _ hBig, mean_eq_iSup_clip _ (measurable_occupation q hr hp hp' hLoad n hn)]
  apply congrArg iSup
  funext cap
  apply congrArg ENNReal.ofReal
  exact test_integral_eq r q h fixed hr hp hp' hLoad (clip (cap : NNReal) ∘ population n hn)
    ((measurable_clip _).comp (measurable_population n hn)) cap (fun _ => clip_bound _ _)

theorem population_decomposition {d k : ℕ} (h : 0 + k ≤ d)
    (state : Cube d) (n : ℕ) (hn : n ≤ k) :
    population n (show n ≤ d by omega) state =
      ∑ fixed : Component d 0 k, population n hn (OrdinaryBlockPathLaw.cube h fixed state) := by
  calc
    _ = ∑ j : Fin n, ∑ fixed : Component d 0 k, ∑ v : Address k,
      (FifoPopulationAccounting.countOfWork (state ⟨j.val, by omega⟩ (assemble fixed v) false) +
        FifoPopulationAccounting.countOfWork (state ⟨j.val, by omega⟩ (assemble fixed v) true)) := by
      unfold population
      apply Finset.sum_congr rfl
      intro j hj
      exact ButterflyPopulationSums.address_sum h _
    _ = ∑ fixed : Component d 0 k, ∑ j : Fin n, ∑ v : Address k,
      (FifoPopulationAccounting.countOfWork (state ⟨j.val, by omega⟩ (assemble fixed v) false) +
        FifoPopulationAccounting.countOfWork (state ⟨j.val, by omega⟩ (assemble fixed v) true)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro fixed hf
      unfold population OrdinaryBlockPathLaw.cube
      apply Finset.sum_congr rfl
      intro j hj
      have hStage : stage h (⟨j.val, by omega⟩ : Fin k) = (⟨j.val, by omega⟩ : Fin d) := by
        apply Fin.ext
        simp only [stage, Nat.zero_add]
      rw [hStage]

/-- Exact stationary prefix dimension reduction; component laws follow
from the physical graph isomorphism and original input/routing laws. -/
theorem dimension_reduction (r q : ℕ) (h : 0 + (q + 1) ≤ r + 1)
    {rate : NNReal} {p : unitInterval} (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n ≤ q + 1) :
    mean r hr hp hp' hLoad n (by omega) =
      ∑ _fixed : Component (r + 1) 0 (q + 1), mean q hr hp hp' hLoad n hn := by
  unfold mean
  calc
    _ = ∫⁻ sample, ∑ fixed : Component (r + 1) 0 (q + 1),
      population n hn (OrdinaryBlockPathLaw.cube h fixed
        (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad r (by omega)).reference.base.measure :=
      by
        apply lintegral_congr
        intro sample
        exact population_decomposition (d := r + 1) (k := q + 1) h
          (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample)) n hn
    _ = ∑ fixed : Component (r + 1) 0 (q + 1), ∫⁻ sample,
      population n hn (OrdinaryBlockPathLaw.cube h fixed
        (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad r (by omega)).reference.base.measure :=
        lintegral_finsetSum' _ (fun fixed _ => ((measurable_population n hn).comp
          ((OrdinaryBlockPathLaw.measurable_cube h fixed).comp
            (measurable_view.comp (JointStationaryNetwork.measurable_state _ 0)))).aemeasurable)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro fixed hf
      exact block_mean_eq r q h fixed hr hp hp' hLoad n hn
end ButterflyQueues.StationaryBlockMeans
