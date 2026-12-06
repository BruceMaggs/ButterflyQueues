module
public import ButterflyQueues.PSFirstPrefixConversion
public import ButterflyQueues.ClippedComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ButterflyQueues.FiniteListSpace
noncomputable section
namespace ButterflyQueues.PSFirstExpectation
open Butterfly ButterflyDecomposition ClippedPopulation RoutedPoissonSourceLaw
variable {d : ℕ}

def count (time : ℝ) (path : Measure (ℝ × ℝ)) : ENNReal := (PSJointQueue.pathState time path).length
theorem measurable_count (time : ℝ) : Measurable (count time) :=
  (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
    (FiniteListSpace.measurable_length.comp (PSJointQueue.measurable_pathState time))

theorem count_identDistrib {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (time : ℝ) :
    IdentDistrib (count time) (count 0) (PSCycles.pathLaw rate) (PSCycles.pathLaw rate) :=
  (PSJointQueue.path_stationary hr hRate time).comp
    (((measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp
      FiniteListSpace.measurable_length).comp measurable_fst)

def input (stage : Fin d) (fixed : Component d 1 (d - 1)) (port : Bool)
    (pair : PSAuxiliaryLayer.Sample (Address d) × (Fin (d - 1) → TailCoupling.Marks (d - 1)))
    (v : Address (d - 1)) : Measure (ℝ × ℝ) :=
  if port then PSFirstPrefixConversion.componentRight stage fixed pair.1 v
  else PSFirstPrefixConversion.componentLeft fixed pair.1 v

theorem measurable_input (stage : Fin d) (fixed : Component d 1 (d - 1)) (port : Bool) (v : Address (d - 1)) :
    Measurable (fun pair => input stage fixed port pair v) := by
  cases port
  · exact (measurable_pi_apply false).comp ((measurable_pi_apply (assemble fixed v)).comp measurable_fst)
  · exact (measurable_pi_apply true).comp ((measurable_pi_apply (flipBit stage (assemble fixed v))).comp measurable_fst)

theorem input_preserving (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (v : Address (d - 1)) (port : Bool) :
    MeasurePreserving (fun pair => input stage fixed port pair v)
      ((PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p))
      (PSCycles.pathLaw (portRate rate p port)) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  cases port
  · exact (PSBoundaryCoupling.port_preserving rate p hLoad (assemble fixed v) false
      (PSBoundaryCoupling.port_rate_pos hr p hp hp' false)).comp measurePreserving_fst
  · exact (PSBoundaryCoupling.port_preserving rate p hLoad (flipBit stage (assemble fixed v)) true
      (PSBoundaryCoupling.port_rate_pos hr p hp hp' true)).comp measurePreserving_fst

def portMean (rate : NNReal) (p : unitInterval) (port : Bool) (cap : NNReal) : ℝ :=
  ∫ path, clip cap (count 0 path) ∂PSCycles.pathLaw (portRate rate p port)

def firstClips (stage : Fin d) (fixed : Component d 1 (d - 1)) (cap : NNReal) (time : ℝ)
    (pair : PSAuxiliaryLayer.Sample (Address d) × (Fin (d - 1) → TailCoupling.Marks (d - 1))) : ℝ :=
  ∑ v : Address (d - 1), (clip cap (count time (input stage fixed false pair v)) +
    clip cap (count time (input stage fixed true pair v)))

theorem first_integral (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (cap : NNReal) (time : ℝ) :
    (∫ pair, firstClips stage fixed cap time pair
      ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) =
      ∑ _v : Address (d - 1), (portMean rate p false cap + portMean rate p true cap) := by
  have := PSAuxiliarySwitch.law_probability rate p hLoad
  have : IsProbabilityMeasure (PSAuxiliaryLayer.law (Address d) rate p) := by
    unfold PSAuxiliaryLayer.law
    infer_instance
  let P := (PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)
  have hM (v : Address (d - 1)) (port : Bool) : Measurable (fun pair => count time (input stage fixed port pair v)) :=
    (measurable_count time).comp (input_preserving stage fixed hr p hp hp' hLoad v port).measurable
  have hI (v : Address (d - 1)) (port : Bool) : Integrable
      (fun pair => clip cap (count time (input stage fixed port pair v))) P := clip_integrable P cap (hM v port)
  have hPort (v : Address (d - 1)) (port : Bool) :
      (∫ pair, clip cap (count time (input stage fixed port pair v)) ∂P) = portMean rate p port cap := by
    have hLaw := (input_preserving stage fixed hr p hp hp' hLoad v port).hasLaw.integral_comp
      (((measurable_clip cap).comp (measurable_count time)).aestronglyMeasurable)
    exact hLaw.trans ((count_identDistrib (PSBoundaryCoupling.port_rate_pos hr p hp hp' port)
      (PSAuxiliarySwitch.port_load rate p hLoad port) time).comp (measurable_clip cap)).integral_eq
  unfold firstClips
  change (∫ pair, ∑ v : Address (d - 1), (clip cap (count time (input stage fixed false pair v)) + clip cap (count time (input stage fixed true pair v))) ∂P) = _
  rw [integral_finsetSum (f := fun v pair => clip cap (count time (input stage fixed false pair v)) +
    clip cap (count time (input stage fixed true pair v))) Finset.univ (fun v _ => (hI v false).add (hI v true))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [integral_add (hI v false) (hI v true), hPort v false, hPort v true]

theorem first_limit (stage : Fin d) (fixed : Component d 1 (d - 1))
    {rate : NNReal} (hr : 0 < rate) (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (cap : NNReal) :
    Tendsto (fun n : ℕ => ∫ pair, firstClips stage fixed cap (n : ℝ) pair
      ∂(PSAuxiliaryLayer.law (Address d) rate p).prod (RatedButterfly.routingLaw (d - 1) p)) atTop
      (𝓝 (∑ _v : Address (d - 1), (portMean rate p false cap + portMean rate p true cap))) := by
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall (fun n => (first_integral stage fixed hr p hp hp' hLoad cap n).symm)

theorem port_mean_nonneg (rate : NNReal) (p : unitInterval) (port : Bool) (cap : NNReal) :
    0 ≤ portMean rate p port cap := integral_nonneg (fun _ => clip_nonneg cap _)

theorem port_mean_bound {rate : NNReal} (hr : 0 < rate) (hLoad : (rate : ℝ) < 1) (cap : NNReal) :
    ENNReal.ofReal (∫ path, clip cap (count 0 path) ∂PSCycles.pathLaw rate) ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  have := PSCycles.pathLaw_probability hr hLoad
  rw [clip_integral _ cap (measurable_count 0)]
  exact (lintegral_mono (fun _ => min_le_left _ _)).trans_eq (PSPopulationMean.population_lintegral hr hLoad)

theorem first_mean_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (cap : NNReal) :
    ENNReal.ofReal (∑ _v : Address k, (portMean rate p false cap + portMean rate p true cap)) ≤
      ∑ _v : Address k,
        (ENNReal.ofReal ((portRate rate p false : ℝ) / (1 - (portRate rate p false : ℝ))) +
          ENNReal.ofReal ((portRate rate p true : ℝ) / (1 - (portRate rate p true : ℝ)))) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg
    (port_mean_nonneg rate p false cap) (port_mean_nonneg rate p true cap))]
  apply Finset.sum_le_sum
  intro v hv
  rw [ENNReal.ofReal_add (port_mean_nonneg rate p false cap) (port_mean_nonneg rate p true cap)]
  exact add_le_add
    (port_mean_bound (PSBoundaryCoupling.port_rate_pos hr p hp hp' false) (PSAuxiliarySwitch.port_load rate p hLoad false) cap)
    (port_mean_bound (PSBoundaryCoupling.port_rate_pos hr p hp hp' true) (PSAuxiliarySwitch.port_load rate p hLoad true) cap)
end ButterflyQueues.PSFirstExpectation
