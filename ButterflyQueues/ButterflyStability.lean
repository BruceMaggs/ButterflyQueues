module
public import ButterflyQueues.FirstLevelCoupling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.FiniteStationaryCoupling
open Butterfly JointStationaryNetwork

variable {d : ℕ} {rate : ℝ≥0} {p : unitInterval}

theorem reference_identDistrib (model : Construction d rate p) (t : ℝ) :
    IdentDistrib (fun sample => snapshot model.reference t (model.projection sample))
      (snapshot model.reference 0) model.measure model.reference.base.measure := by
  have hProjected : IdentDistrib (fun sample => snapshot model.reference t (model.projection sample))
      (snapshot model.reference t) model.measure model.reference.base.measure := by
    refine ⟨((measurable_snapshot model.reference t).comp model.projection_preserving.measurable).aemeasurable,
      (measurable_snapshot model.reference t).aemeasurable, ?_⟩
    change model.measure.map (snapshot model.reference t ∘ model.projection) = _
    rw [← Measure.map_map (measurable_snapshot model.reference t) model.projection_preserving.measurable,
      model.projection_preserving.map_eq]
  exact hProjected.trans (snapshot_identDistrib model.reference t)

theorem convergence_of_matches (model : Construction d rate p) (hMatches : Matches model)
    (time : ℕ → ℝ) (hTime : Tendsto time atTop atTop) :
    TendstoInDistribution (fun n => finiteSnapshot model (time n)) atTop
      (snapshot model.reference 0) (fun _ => model.measure) model.reference.base.measure := by
  let x := fun n => finiteSnapshot model (time n)
  let y := fun n sample => snapshot model.reference (time n) (model.projection sample)
  let z := snapshot model.reference 0
  have hIdent : ∀ n, IdentDistrib (y n) z model.measure model.reference.base.measure :=
    fun n => reference_identDistrib model (time n)
  have hY : TendstoInDistribution y atTop z (fun _ => model.measure) model.reference.base.measure := by
    apply tendstoInDistribution_of_identDistrib (0 : ℕ)
    · intro n
      exact (hIdent 0).trans (hIdent n).symm
    · exact hIdent 0
  have hx : ∀ n, Measurable (x n) := fun n => measurable_finiteSnapshot model (time n)
  have hy : ∀ n, Measurable (y n) := fun n =>
    (measurable_snapshot model.reference (time n)).comp model.projection_preserving.measurable
  have hDifference : ∀ᵐ sample ∂model.measure,
      Tendsto (fun n => x n sample - y n sample) atTop (𝓝 (0 : Arc d → ℝ)) := by
    filter_upwards [hMatches] with sample hSample
    have hCouple := hTime.eventually hSample.2.2
    have hEq : (fun n => x n sample - y n sample) =ᶠ[atTop] fun _ => (0 : Arc d → ℝ) := by
      filter_upwards [hCouple] with n hn
      apply sub_eq_zero.mpr
      exact congrArg observe hn
    exact tendsto_const_nhds.congr' hEq.symm
  have hMeasure : TendstoInMeasure model.measure (x - y) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hx n).sub (hy n)).aestronglyMeasurable) hDifference
  exact tendstoInDistribution_of_tendstoInMeasure_sub x z hY hMeasure (fun n => (hx n).aemeasurable)

/-- For every fixed finite initial queue configuration, the workload vector
converges to one common stationary law. No coupling or stationarity hypothesis
is supplied: both are constructed from the source law and strict load bound. -/
theorem network_tendstoInDistribution (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → TailCoupling.InitialLayer d)
    (time : ℕ → ℝ) (hTime : Tendsto time atTop atTop) :
    TendstoInDistribution
      (fun n => finiteSnapshot (network d hd hr hp hp' hLoad initial) (time n)) atTop
      (snapshot (JointStationaryNetwork.network d hd hr hp hp' hLoad) 0)
      (fun _ => (network d hd hr hp hp' hLoad initial).measure)
      (JointStationaryNetwork.network d hd hr hp hp' hLoad).base.measure := by
  have h := convergence_of_matches (network d hd hr hp hp' hLoad initial)
    (network_matches d hd hr hp hp' hLoad initial) time hTime
  rw [network_reference d hd hr hp hp' hLoad initial] at h
  exact h

noncomputable def protocolSnapshot (model : Construction d rate p) (t : ℝ) (data : model.Noise) :
    Arc d → ℝ := observe (model.state t data)

theorem measurable_protocolSnapshot (model : Construction d rate p) (t : ℝ) :
    Measurable (protocolSnapshot model t) :=
  measurable_observe.comp (measurable_pi_iff.mpr (fun level => measurable_pi_iff.mpr
    (fun q => model.measurable_state t level q)))

/-- The convergence result holds for the finite-start protocol driven by
its own prescribed source/routing product law, not only on a comparison space. -/
theorem protocol_tendstoInDistribution (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → TailCoupling.InitialLayer d)
    (time : ℕ → ℝ) (hTime : Tendsto time atTop atTop) :
    TendstoInDistribution
      (fun n => protocolSnapshot (network d hd hr hp hp' hLoad initial) (time n)) atTop
      (snapshot (JointStationaryNetwork.network d hd hr hp hp' hLoad) 0)
      (fun _ => (network d hd hr hp hp' hLoad initial).noiseLaw)
      (JointStationaryNetwork.network d hd hr hp hp' hLoad).base.measure := by
  let model := network d hd hr hp hp' hLoad initial
  have h := network_tendstoInDistribution d hd hr hp hp' hLoad initial time hTime
  refine ⟨fun n => (measurable_protocolSnapshot model (time n)).aemeasurable,
    h.aemeasurable_limit, ?_⟩
  have hFunction :
      (fun n : ℕ => (⟨model.noiseLaw.map (protocolSnapshot model (time n)), inferInstance⟩ :
        ProbabilityMeasure (Arc d → ℝ))) =
      (fun n : ℕ => (⟨model.measure.map (finiteSnapshot model (time n)), inferInstance⟩ :
        ProbabilityMeasure (Arc d → ℝ))) := by
    funext n
    apply Subtype.ext
    exact (finiteSnapshot_law model (time n)).symm
  rw [hFunction]
  exact h.tendsto

theorem continuous_convergence_of_matches (model : Construction d rate p) (hMatches : Matches model) :
    TendstoInDistribution (fun t : ℝ => finiteSnapshot model t) atTop
      (snapshot model.reference 0) (fun _ => model.measure) model.reference.base.measure := by
  refine ⟨fun t => (measurable_finiteSnapshot model t).aemeasurable,
    (measurable_snapshot model.reference 0).aemeasurable, ?_⟩
  apply Filter.tendsto_of_seq_tendsto
  intro time hTime
  exact (convergence_of_matches model hMatches time hTime).tendsto

/-- Continuous-time convergence under the finite protocol's independent
source/routing law, to a limit law with no initial-configuration parameter. -/
theorem protocol_continuous_tendstoInDistribution (d : ℕ) (hd : 0 < d) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : Fin d → TailCoupling.InitialLayer d) :
    TendstoInDistribution
      (fun t : ℝ => protocolSnapshot (network d hd hr hp hp' hLoad initial) t) atTop
      (snapshot (JointStationaryNetwork.network d hd hr hp hp' hLoad) 0)
      (fun _ => (network d hd hr hp hp' hLoad initial).noiseLaw)
      (JointStationaryNetwork.network d hd hr hp hp' hLoad).base.measure := by
  let model := network d hd hr hp hp' hLoad initial
  have h := continuous_convergence_of_matches model (network_matches d hd hr hp hp' hLoad initial)
  rw [show model.reference = JointStationaryNetwork.network d hd hr hp hp' hLoad from
    network_reference d hd hr hp hp' hLoad initial] at h
  refine ⟨fun t => (measurable_protocolSnapshot model t).aemeasurable, h.aemeasurable_limit, ?_⟩
  have hFunction :
      (fun t : ℝ => (⟨model.noiseLaw.map (protocolSnapshot model t), inferInstance⟩ :
        ProbabilityMeasure (Arc d → ℝ))) =
      (fun t : ℝ => (⟨model.measure.map (finiteSnapshot model t), inferInstance⟩ :
        ProbabilityMeasure (Arc d → ℝ))) := by
    funext t
    apply Subtype.ext
    exact (finiteSnapshot_law model t).symm
  rw [hFunction]
  exact h.tendsto

end ButterflyQueues.FiniteStationaryCoupling
