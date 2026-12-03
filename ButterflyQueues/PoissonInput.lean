module
public import ButterflyQueues.IIDInput
public import ButterflyQueues.ExponentialMoments
public import Mathlib.MeasureTheory.Integral.Prod

set_option linter.style.header false

/-!
# Exponential-gap inputs with Bernoulli routing

The concrete two-sided product law supplies stationary independent innovations,
integrable net inputs, and forward/backward negative drift under the butterfly
load condition. The workload results concern arrival epochs. The equivalence
of exponential renewal arrivals with the Poisson counting-process definition,
and the construction of a process stationary under real time shifts, remain
separate obligations. Downstream FIFO arrival gaps are not assumed independent.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ButterflyQueues.QueueInput

/-- One unit of work is assigned to the selected output. -/
def routedWork (port mark : Bool) : ℝ := if mark = port then 1 else 0

def portProbability (p : unitInterval) (port : Bool) : ℝ :=
  if port then (p : ℝ) else 1 - (p : ℝ)

/-- An innovation pairs the next Poisson interarrival gap with the current
arrival's independent routing decision. -/
noncomputable def innovationLaw (rate : ℝ) (p : unitInterval) : Measure (ℝ × Bool) :=
  (expMeasure rate).prod (bernoulliMeasure true false p)

theorem innovationLaw_probability {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    IsProbabilityMeasure (innovationLaw rate p) := by
  have := isProbabilityMeasure_expMeasure hr
  unfold innovationLaw
  infer_instance

def netInput (port : Bool) (innovation : ℝ × Bool) : ℝ :=
  routedWork port innovation.2 - innovation.1

theorem measurable_netInput (port : Bool) : Measurable (netInput port) := by
  unfold netInput routedWork
  exact (Measurable.ite (measurableSet_singleton port |>.preimage measurable_snd)
    measurable_const measurable_const).sub measurable_fst

theorem integral_routedWork (p : unitInterval) (port : Bool) :
    ∫ mark, routedWork port mark ∂bernoulliMeasure true false p =
      portProbability p port := by
  rw [integral_bernoulliMeasure]
  cases port <;> simp [routedWork, portProbability]

theorem integrable_netInput {rate : ℝ} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    Integrable (netInput port) (innovationLaw rate p) := by
  have := isProbabilityMeasure_expMeasure hr
  have hWork := (measurePreserving_snd (μ := expMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (integrable_bernoulliMeasure true false p (routedWork port))
  have hGap := (measurePreserving_fst (μ := expMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (integrable_expMeasure_id hr)
  exact hWork.sub hGap

theorem integral_netInput {rate : ℝ} (hr : 0 < rate) (p : unitInterval) (port : Bool) :
    ∫ x, netInput port x ∂innovationLaw rate p = portProbability p port - rate⁻¹ := by
  have := isProbabilityMeasure_expMeasure hr
  have hWork := (measurePreserving_snd (μ := expMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (integrable_bernoulliMeasure true false p (routedWork port))
  have hGap := (measurePreserving_fst (μ := expMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (integrable_expMeasure_id hr)
  simp only [Function.comp_def] at hWork hGap
  change (∫ x : ℝ × Bool, routedWork port x.2 - x.1
    ∂(expMeasure rate).prod (bernoulliMeasure true false p)) = _
  rw [integral_sub hWork hGap, integral_fun_snd,
    integral_fun_fst (fun x : ℝ => x)]
  simp [measureReal_def, integral_routedWork,
    integral_expMeasure_id hr]

theorem port_load_lt_one {rate : ℝ} (hr : 0 ≤ rate) (p : unitInterval)
    (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    rate * portProbability p port < 1 := by
  apply lt_of_le_of_lt _ hLoad
  apply mul_le_mul_of_nonneg_left _ hr
  cases port
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem netInput_mean_neg {rate : ℝ} (hr : 0 < rate) (p : unitInterval)
    (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool) :
    (∫ x, netInput port x ∂innovationLaw rate p) < 0 := by
  rw [integral_netInput hr]
  apply sub_neg.mpr
  have h := port_load_lt_one hr.le p hLoad port
  have hDiv : portProbability p port < 1 / rate :=
    (lt_div_iff₀ hr).mpr (by simpa only [mul_comm] using h)
  simpa only [one_div] using hDiv

/-- Stability at aggregate arrival epochs for either output of a switch driven
by independent exponential gaps and Bernoulli routing decisions. No drift,
stationarity, or stationary workload is assumed. -/
theorem poisson_routed_workload_converges {rate : ℝ} (hr : 0 < rate) (p : unitInterval)
    (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1) (port : Bool)
    (initial : (ℤ → ℝ × Bool) → ℝ) (hInitial : Measurable initial)
    (hNonneg : ∀ᵐ ω ∂inputLaw (innovationLaw rate p), 0 ≤ initial ω) :
    letI := innovationLaw_probability hr p
    TendstoInDistribution
      (fun n ω => Loynes.workload (fun k => netInput port (ω (k : ℤ))) (initial ω) n)
      atTop (fun ω => Loynes.backwardWorkload (fun i => netInput port (ω i)) 0)
      (fun _ => inputLaw (innovationLaw rate p)) (inputLaw (innovationLaw rate p)) := by
  have := innovationLaw_probability hr p
  exact workload_converges (innovationLaw rate p) (netInput port)
    (measurable_netInput port) (integrable_netInput hr p port)
    (netInput_mean_neg hr p hLoad port) initial hInitial hNonneg

end ButterflyQueues.QueueInput

