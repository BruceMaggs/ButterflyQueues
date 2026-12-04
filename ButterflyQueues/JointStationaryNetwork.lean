module
public import ButterflyQueues.RetainedInitialLayer
public import ButterflyQueues.StationaryQueueWorkload

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.JointStationaryNetwork
open Butterfly
open StationaryLayerClosure

abbrev History (dimension : ℕ) := ℕ → (Address dimension × Bool) → ℝ≥0∞
abbrev Trajectory (dimension : ℕ) := ℝ → History dimension

/-- Earlier queue states remain on the same nested sample space when another
service level is added. Covariance is joint under one real-time shift. -/
structure StatefulLayer (dimension : ℕ) (rate : ℝ≥0) (p : unitInterval) where
  base : Layer dimension rate p
  length : ℕ
  state : ℝ → base.Sample → History dimension
  measurable_state : ∀ t level q, Measurable (fun ω => state t ω level q)
  covariance : ∀ h t ω, state (t + h) (base.input.timeShift h ω) = state t ω
  finite_state : ∀ᵐ ω ∂base.measure, ∀ level q, state 0 ω level q ≠ ⊤

variable {dimension : ℕ} {rate : ℝ≥0} {p : unitInterval}

noncomputable def first (dimension : ℕ) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    StatefulLayer dimension rate p where
  base := RetainedInitialLayer.layer dimension hr p hp hp' hLoad
  length := 1
  state t sample level q := if level = 0 then
    MarkedWorkload.workload (sample.val.1 q.1 q.2) t else 0
  measurable_state t level q := by
    by_cases h : level = 0
    · simp only [ite_eq_left h]
      exact (MarkedWorkload.measurable_workload t).comp
        ((measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp
          (measurable_fst.comp measurable_subtypeVal)))
    · simp only [ite_eq_right h]
      exact measurable_const
  covariance h t sample := by
    funext level q
    by_cases hLevel : level = 0
    · simp only [ite_eq_left hLevel]
      change MarkedWorkload.workload
        ((StationaryFirstLevel.moveOrigin (-h) (sample.val.1 q.1)) q.2) (t + h) = _
      change MarkedWorkload.workload
        ((sample.val.1 q.1 q.2).map (MarkedCampbell.translate (- -h))) (t + h) = _
      simp only [neg_neg]
      exact MarkedWorkload.workload_translate _ t h
    · simp only [ite_eq_right hLevel]

  finite_state := by
    filter_upwards [RetainedInitialLayer.ae_workloads_finite dimension hr p hp hp' hLoad]
      with sample hSample
    intro level q
    by_cases hLevel : level = 0
    · simpa only [ite_eq_left hLevel] using hSample q.1 q.2
    · simp only [ite_eq_right hLevel]
      exact ENNReal.zero_ne_top

noncomputable def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : StatefulLayer dimension rate p) (stage : Fin dimension) :
    StatefulLayer dimension rate p where
  base := StationaryLayerClosure.next hr hp hp' hLoad old.base stage
  length := old.length + 1
  state t sample level q := if level = old.length then
    StationaryButterflyStep.queueWorkload old.base.input stage sample t q
    else old.state t (nextProjection hr hp hp' hLoad old.base stage sample) level q
  measurable_state t level q := by
    by_cases h : level = old.length
    · simp only [ite_eq_left h]
      exact StationaryButterflyStep.measurable_queueWorkload old.base.input stage t q
    · simp only [ite_eq_right h]
      exact (old.measurable_state t level q).comp
        (nextProjection_preserving hr hp hp' hLoad old.base stage).measurable
  covariance h t sample := by
    funext level q
    by_cases hLevel : level = old.length
    · simp only [ite_eq_left hLevel]
      exact StationaryButterflyStep.queueWorkload_covariance old.base.input stage h t sample q
    · simp only [ite_eq_right hLevel]
      rw [nextProjection_timeShift]
      exact congrFun (congrFun (old.covariance h t _) level) q
  finite_state := by
    have hOld := (nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae
      old.finite_state
    filter_upwards [hOld] with sample hSample
    intro level q
    by_cases hLevel : level = old.length
    · simp only [ite_eq_left hLevel]
      exact StationaryButterflyStep.queueWorkload_ne_top old.base.input stage sample 0 q
    · simpa only [ite_eq_right hLevel] using hSample level q

noncomputable def iterate (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    List (Fin dimension) → StatefulLayer dimension rate p → StatefulLayer dimension rate p
  | [], old => old
  | stage :: stages, old => iterate hr hp hp' hLoad stages (next hr hp hp' hLoad old stage)

theorem iterate_length (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (stages : List (Fin dimension)) (old : StatefulLayer dimension rate p) :
    (iterate hr hp hp' hLoad stages old).length = old.length + stages.length := by
  induction stages generalizing old with
  | nil => rfl
  | cons stage stages ih =>
      rw [iterate, ih]
      change old.length + 1 + stages.length = old.length + (stages.length + 1)
      omega

def stages (dimension : ℕ) : List (Fin dimension) :=
  List.ofFn (fun i : Fin (dimension - 1) =>
    (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le dimension 1)⟩ : Fin dimension))

/-- One nested probability space carrying the first source level and all
downstream service levels of the actual butterfly stage sequence. -/
noncomputable def network (dimension : ℕ) (_hDimension : 0 < dimension) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    StatefulLayer dimension rate p :=
  iterate hr hp hp' hLoad (stages dimension) (first dimension hr hp hp' hLoad)

theorem network_length (dimension : ℕ) (hDimension : 0 < dimension) (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (network dimension hDimension hr hp hp' hLoad).length = dimension := by
  rw [network, iterate_length]
  simp only [first, stages, List.length_ofFn]
  omega

noncomputable def trajectory (layer : StatefulLayer dimension rate p) (sample : layer.base.Sample) :
    Trajectory dimension := fun t => layer.state t sample

theorem measurable_trajectory (layer : StatefulLayer dimension rate p) :
    Measurable (trajectory layer) :=
  measurable_pi_iff.mpr (fun t => measurable_pi_iff.mpr (fun level =>
    measurable_pi_iff.mpr (fun q => layer.measurable_state t level q)))

def translate (h : ℝ) (path : Trajectory dimension) : Trajectory dimension := fun t => path (t + h)

theorem measurable_translate (h : ℝ) : Measurable (@translate dimension h) :=
  measurable_pi_iff.mpr (fun t => measurable_pi_apply (t + h))

noncomputable def trajectoryLaw (layer : StatefulLayer dimension rate p) : Measure (Trajectory dimension) :=
  layer.base.measure.map (trajectory layer)

theorem trajectoryLaw_probability (layer : StatefulLayer dimension rate p) :
    IsProbabilityMeasure (trajectoryLaw layer) := by unfold trajectoryLaw; infer_instance

/-- Full real-time process stationarity of all retained service levels
together, rather than only separate one-level or one-time marginals. -/
theorem trajectoryLaw_stationary (layer : StatefulLayer dimension rate p) (h : ℝ) :
    (trajectoryLaw layer).map (translate h) = trajectoryLaw layer := by
  have hFunction : translate h ∘ trajectory layer =
      trajectory layer ∘ layer.base.input.timeShift (-h) := by
    funext sample t
    change layer.state (t + h) sample = layer.state t (layer.base.input.timeShift (-h) sample)
    have hc := layer.covariance (-h) (t + h) sample
    simpa only [add_neg_cancel_right] using hc.symm
  rw [trajectoryLaw, Measure.map_map (measurable_translate h) (measurable_trajectory layer),
    hFunction, ← Measure.map_map (measurable_trajectory layer)
      (layer.base.input.preserving (-h)).measurable,
    (layer.base.input.preserving (-h)).map_eq]

theorem measurable_state (layer : StatefulLayer dimension rate p) (t : ℝ) :
    Measurable (layer.state t) :=
  measurable_pi_iff.mpr (fun level => measurable_pi_iff.mpr
    (fun q => layer.measurable_state t level q))

theorem state_identDistrib (layer : StatefulLayer dimension rate p) (t : ℝ) :
    IdentDistrib (layer.state t) (layer.state 0) layer.base.measure layer.base.measure := by
  have hFunction : layer.state t = layer.state 0 ∘ layer.base.input.timeShift (-t) := by
    funext sample
    change layer.state t sample = layer.state 0 (layer.base.input.timeShift (-t) sample)
    have h := layer.covariance (-t) t sample
    simpa only [add_neg_cancel] using h.symm
  refine ⟨(measurable_state layer t).aemeasurable,
    (measurable_state layer 0).aemeasurable, ?_⟩
  rw [hFunction, ← Measure.map_map (measurable_state layer 0)
    (layer.base.input.preserving (-t)).measurable, (layer.base.input.preserving (-t)).map_eq]

def observe (history : History dimension) : Arc dimension → ℝ :=
  fun arc => (history arc.1.val (arc.2.1, arc.2.2)).toReal

theorem measurable_observe : Measurable (@observe dimension) :=
  measurable_pi_iff.mpr (fun arc => ENNReal.measurable_toReal.comp
    ((measurable_pi_apply (arc.2.1, arc.2.2)).comp (measurable_pi_apply arc.1.val)))

noncomputable def snapshot (layer : StatefulLayer dimension rate p) (t : ℝ)
    (sample : layer.base.Sample) : Arc dimension → ℝ := observe (layer.state t sample)

theorem measurable_snapshot (layer : StatefulLayer dimension rate p) (t : ℝ) :
    Measurable (snapshot layer t) := measurable_observe.comp (measurable_state layer t)

theorem snapshot_identDistrib (layer : StatefulLayer dimension rate p) (t : ℝ) :
    IdentDistrib (snapshot layer t) (snapshot layer 0) layer.base.measure layer.base.measure :=
  (state_identDistrib layer t).comp measurable_observe

theorem ae_state_finite (layer : StatefulLayer dimension rate p) (t : ℝ) :
    ∀ᵐ sample ∂layer.base.measure, ∀ level q, layer.state t sample level q ≠ ⊤ := by
  have hSet : MeasurableSet {history : History dimension | ∀ level q, history level q ≠ ⊤} := by
    have hEach (level : ℕ) (q : Address dimension × Bool) :
        MeasurableSet {history : History dimension | history level q ≠ ⊤} :=
      (measurableSet_eq_fun
        ((measurable_pi_apply q).comp (measurable_pi_apply level)) measurable_const).compl
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter
      (fun level => MeasurableSet.iInter (fun q => hEach level q))
  exact (state_identDistrib layer t).symm.ae_snd hSet layer.finite_state

noncomputable def stationaryLaw (layer : StatefulLayer dimension rate p) : Measure (Arc dimension → ℝ) :=
  layer.base.measure.map (snapshot layer 0)

theorem stationaryLaw_probability (layer : StatefulLayer dimension rate p) :
    IsProbabilityMeasure (stationaryLaw layer) := by unfold stationaryLaw; infer_instance

theorem snapshot_law (layer : StatefulLayer dimension rate p) (t : ℝ) :
    layer.base.measure.map (snapshot layer t) = stationaryLaw layer :=
  (snapshot_identDistrib layer t).map_eq

/-- Stationarity of the comparator is discharged by the concrete assembled
process. The remaining hypothesis is exact eventual coupling of the process
being compared; this theorem does not assume that coupling has been built. -/
theorem convergence_of_eventual_coupling (layer : StatefulLayer dimension rate p)
    (x : ℕ → layer.base.Sample → Arc dimension → ℝ) (time : ℕ → ℝ)
    (hx : ∀ n, Measurable (x n))
    (hCouple : ∀ᵐ sample ∂layer.base.measure, ∀ᶠ n : ℕ in atTop,
      x n sample = snapshot layer (time n) sample) :
    TendstoInDistribution x atTop (snapshot layer 0) (fun _ => layer.base.measure)
      layer.base.measure :=
  TailCoupling.tendstoInDistribution_of_stationary_coupling x
    (fun n => snapshot layer (time n)) (snapshot layer 0) hx
    (fun n => measurable_snapshot layer (time n))
    (fun n => snapshot_identDistrib layer (time n)) hCouple

end ButterflyQueues.JointStationaryNetwork
