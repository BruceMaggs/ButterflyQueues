module
public import ButterflyQueues.ButterflyAddressTranslation
public import ButterflyQueues.StationaryLevelMeans
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ButterflyQueues.StationarySwitchMeans
open Butterfly ButterflyDecomposition ClippedPopulation PoissonFifoLimits StationaryPrefixRecurrence StationaryLevelMeans
variable {rate : NNReal} {p : unitInterval}

theorem test_invariant (k : ℕ) (c : Address (k + 1))
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (φ : Cube (k + 1) → ℝ) (hφ : Measurable φ) (K : ℝ) (hBound : ∀ state, ‖φ state‖ ≤ K) :
    (∫ sample, φ (ButterflyAddressTranslation.cube c
      (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample)))
      ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure) =
    ∫ sample, φ (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
      ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure := by
  have := StationaryBlockMeans.futureLaw_probability rate
  have hIdent : IdentDistrib
      (ButterflyAddressTranslation.projection c ∘ LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty))
      (LCFSBoundaryStateLaw.ordinary (fun _ => FifoLayerAccounting.empty))
      ((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p))
      ((Measure.infinitePi (fun _ : Address (k + 1) => LCFSBoundaryRouting.futureLaw rate)).prod
        (RatedButterfly.routingLaw (k + 1) p)) :=
    ⟨((ButterflyAddressTranslation.measurable_projection c).comp
      (LCFSBoundaryStateLaw.measurable_ordinary _)).aemeasurable,
      (LCFSBoundaryStateLaw.measurable_ordinary _).aemeasurable,
      ButterflyAddressTranslation.path_law c (LCFSBoundaryRouting.futureLaw rate) p⟩
  have hBig := PoissonFifoLimits.observation_limit k hr hp hp' hLoad (φ ∘ ButterflyAddressTranslation.cube c)
    (hφ.comp (ButterflyAddressTranslation.measurable_cube c)) K (fun _ => hBound _)
  have hSmall := PoissonFifoLimits.observation_limit k hr hp hp' hLoad φ hφ K hBound
  have hSeq (j : ℕ) := (hIdent.comp (hφ.comp (measurable_pi_apply (j : ℝ)))).integral_eq
  simp only [Function.comp_def, ButterflyAddressTranslation.projection, ButterflyAddressTranslation.cube] at hSeq hBig
  exact tendsto_nhds_unique (hBig.congr' (Eventually.of_forall hSeq)) hSmall

def switch {d : ℕ} (j : Fin d) (v : Address d) (state : Cube d) : ENNReal :=
  FifoPopulationAccounting.countOfWork (state j v false) + FifoPopulationAccounting.countOfWork (state j v true)

theorem measurable_switch {d : ℕ} (j : Fin d) (v : Address d) : Measurable (switch j v) :=
  (FifoPopulationAccounting.measurable_countOfWork.comp ((measurable_pi_apply false).comp
    ((measurable_pi_apply v).comp (measurable_pi_apply j)))).add
    (FifoPopulationAccounting.measurable_countOfWork.comp ((measurable_pi_apply true).comp
      ((measurable_pi_apply v).comp (measurable_pi_apply j))))

def nodeMean (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) : ENNReal :=
  ∫⁻ sample, switch j v (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))
    ∂(NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference.base.measure

theorem node_mean_translate (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (c v : Address (k + 1)) :
    nodeMean k hr hp hp' hLoad j (ButterflyAddressTranslation.translate c v) = nodeMean k hr hp hp' hLoad j v := by
  have hM (w : Address (k + 1)) : Measurable (fun sample => switch j w
      (view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))) :=
    (measurable_switch j w).comp (measurable_view.comp (JointStationaryNetwork.measurable_state _ 0))
  unfold nodeMean
  rw [mean_eq_iSup_clip _ (hM _), mean_eq_iSup_clip _ (hM _)]
  apply congrArg iSup
  funext cap
  apply congrArg ENNReal.ofReal
  exact test_invariant k c hr hp hp' hLoad (clip (cap : NNReal) ∘ switch j v)
    ((measurable_clip _).comp (measurable_switch j v)) cap (fun _ => clip_bound _ _)

theorem node_mean_eq (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (v w : Address (k + 1)) :
    nodeMean k hr hp hp' hLoad j v = nodeMean k hr hp hp' hLoad j w := by
  have h := node_mean_translate k hr hp hp' hLoad j (fun i => Bool.xor (v i) (w i)) v
  rw [ButterflyAddressTranslation.transitive] at h
  exact h.symm

theorem level_sum (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) :
    levelMean k hr hp hp' hLoad j = ∑ v : Address (k + 1), nodeMean k hr hp hp' hLoad j v := by
  exact lintegral_finsetSum' _ (fun v _ => ((measurable_switch j v).comp
    (measurable_view.comp (JointStationaryNetwork.measurable_state _ 0))).aemeasurable)

theorem level_eq_card (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    levelMean k hr hp hp' hLoad j = (Fintype.card (Address (k + 1)) : ENNReal) * nodeMean k hr hp hp' hLoad j v := by
  rw [level_sum]
  calc
    _ = ∑ _w : Address (k + 1), nodeMean k hr hp hp' hLoad j v :=
      Finset.sum_congr rfl (fun w _ => node_mean_eq k hr hp hp' hLoad j w v)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem node_mean_le_large (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 2)) (v : Address (k + 2)) :
    nodeMean (k + 1) hr hp hp' hLoad j v ≤ nodeBound rate p := by
  have h := level_mean_le k hr hp hp' hLoad j
  rw [level_eq_card (k + 1) hr hp hp' hLoad j v] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (ENNReal.mul_le_mul_iff_right
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card (Address (k + 2)) ≠ 0))
    (ENNReal.natCast_ne_top _)).mp h

theorem node_mean_block (r q : ℕ) (h : 0 + (q + 1) ≤ r + 1) (fixed : Component (r + 1) 0 (q + 1))
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (q + 1)) (v : Address (q + 1)) :
    nodeMean r hr hp hp' hLoad (stage h j) (assemble fixed v) = nodeMean q hr hp hp' hLoad j v := by
  have hBig : Measurable (fun sample => switch (stage h j) (assemble fixed v)
      (view ((NativeFifoHistory.model (d := r + 1) hr hp hp' hLoad r (by omega)).reference.state 0 sample))) :=
    (measurable_switch _ _).comp (measurable_view.comp (JointStationaryNetwork.measurable_state _ 0))
  have hSmall : Measurable (fun sample => switch j v
      (view ((NativeFifoHistory.model (d := q + 1) hr hp hp' hLoad q (by omega)).reference.state 0 sample))) :=
    (measurable_switch _ _).comp (measurable_view.comp (JointStationaryNetwork.measurable_state _ 0))
  unfold nodeMean
  rw [mean_eq_iSup_clip _ hBig, mean_eq_iSup_clip _ hSmall]
  apply congrArg iSup
  funext cap
  apply congrArg ENNReal.ofReal
  exact StationaryBlockMeans.test_integral_eq r q h fixed hr hp hp' hLoad (clip (cap : NNReal) ∘ switch j v)
    ((measurable_clip _).comp (measurable_switch j v)) cap (fun _ => clip_bound _ _)

/-- The stationary population bound at every individual FIFO switch,
including the jobs in service, for positive rates and interior routing. -/
theorem node_mean_le (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    nodeMean k hr hp hp' hLoad j v ≤ nodeBound rate p := by
  cases k with
  | zero =>
    let h : 0 + (0 + 1) ≤ 1 + 1 := by omega
    let fixed : Component (1 + 1) 0 (0 + 1) := fun _ => false
    rw [← node_mean_block 1 0 h fixed hr hp hp' hLoad j v]
    exact node_mean_le_large 0 hr hp hp' hLoad _ _
  | succ k => exact node_mean_le_large k hr hp hp' hLoad j v

theorem queue_size_bound_interior (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (j : Fin (k + 1)) (v : Address (k + 1)) :
    nodeMean k hr hp hp' hLoad j v ≤ ENNReal.ofReal
      (((rate : ℝ) * (p : ℝ)) / (1 - (rate : ℝ) * (p : ℝ)) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  rw [← nodeBound_eq_paper rate p hLoad]
  exact node_mean_le k hr hp hp' hLoad j v
end ButterflyQueues.StationarySwitchMeans
