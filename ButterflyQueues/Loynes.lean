module

public import ButterflyQueues.Campbell
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.StrongLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-!
# Constructive single-queue workload stability

The backward workload is defined by the supremum of finite past-work sums.
Backward negative drift proves that this supremum is bounded and satisfies
Lindley's recurrence. Forward negative drift proves finite-time coupling for
any two finite initial workloads. No stationary queue law or convergence
conclusion is assumed. Applying this to concrete Poisson butterfly inputs
still requires construction of those inputs and the corresponding drift laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace ButterflyQueues
namespace Loynes

/-- Lindley recursion for workload at successive arrivals. An increment is
service work minus the next interarrival time. -/
def workload (increment : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => max 0 (workload increment initial n + increment n)

/-- Cumulative unreflected net input. -/
def forwardSum (increment : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, increment i

/-- Empty-start workload is always nonnegative. -/
theorem workload_zero_nonneg (increment : ℕ → ℝ) (n : ℕ) :
    0 ≤ workload increment 0 n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- Explicit influence of a finite nonnegative initial workload. -/
theorem workload_initial (increment : ℕ → ℝ) (initial : ℝ) (hInitial : 0 ≤ initial)
    (n : ℕ) :
    workload increment initial n =
      max (workload increment 0 n) (initial + forwardSum increment n) := by
  induction n with
  | zero => simp [workload, forwardSum, max_eq_right hInitial]
  | succ n ih =>
      simp only [workload, ih, forwardSum, Finset.sum_range_succ]
      rw [← max_add_add_right]
      simp only [max_assoc, add_assoc]

/-- Negative cumulative-input drift makes a finite initial workload irrelevant
after a finite, path-dependent time. -/
theorem eventually_couple_zero (increment : ℕ → ℝ) (initial : ℝ)
    (hInitial : 0 ≤ initial)
    (hDrift : Tendsto (forwardSum increment) atTop atBot) :
    ∀ᶠ n in atTop, workload increment initial n = workload increment 0 n := by
  have hBound : ∀ᶠ n in atTop, forwardSum increment n ≤ -initial :=
    (tendsto_atBot.mp hDrift) (-initial)
  filter_upwards [hBound] with n hn
  rw [workload_initial increment initial hInitial n]
  apply max_eq_left
  have hNonneg := workload_zero_nonneg increment n
  linarith

/-- Any two finite nonnegative initial workloads eventually couple exactly.
The initial workloads need not be independent of the driving input. -/
theorem eventually_couple (increment : ℕ → ℝ) (first second : ℝ)
    (hFirst : 0 ≤ first) (hSecond : 0 ≤ second)
    (hDrift : Tendsto (forwardSum increment) atTop atBot) :
    ∀ᶠ n in atTop, workload increment first n = workload increment second n := by
  filter_upwards [eventually_couple_zero increment first hFirst hDrift,
    eventually_couple_zero increment second hSecond hDrift] with n hF hS
  exact hF.trans hS.symm

/-- Net work contributed by the n arrivals preceding integer label time. -/
def pastSum (increment : ℤ → ℝ) (time : ℤ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, increment (time - 1 - j)

/-- Adding the newest past increment. -/
theorem pastSum_succ (increment : ℤ → ℝ) (time : ℤ) (n : ℕ) :
    pastSum increment (time + 1) (n + 1) = pastSum increment time n + increment time := by
  unfold pastSum
  rw [Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    push_cast
    omega
  · congr 1
    omega

/-- The remote-past workload, constructed directly from input increments.
On a backward-stable input it is a finite real supremum of past work. -/
noncomputable def backwardWorkload (increment : ℤ → ℝ) (time : ℤ) : ℝ :=
  ⨆ n : ℕ, pastSum increment time n

/-- Negative backward drift gives the boundedness needed by the real supremum. -/
theorem pastSum_bounded (increment : ℤ → ℝ) (time : ℤ)
    (hDrift : Tendsto (pastSum increment time) atTop atBot) :
    BddAbove (Set.range (pastSum increment time)) :=
  bddAbove_range_of_tendsto_atTop_atBot hDrift

/-- The constructed workload is nonnegative on a backward-stable input. -/
theorem backwardWorkload_nonneg (increment : ℤ → ℝ) (time : ℤ)
    (hBound : BddAbove (Set.range (pastSum increment time))) :
    0 ≤ backwardWorkload increment time := by
  have hZero : pastSum increment time 0 = 0 := by simp [pastSum]
  calc
    (0 : ℝ) = pastSum increment time 0 := hZero.symm
    _ ≤ backwardWorkload increment time := le_ciSup hBound 0

/-- The remote-past construction satisfies the actual queue recurrence. -/
theorem backwardWorkload_recursion (increment : ℤ → ℝ) (time : ℤ)
    (hBound : BddAbove (Set.range (pastSum increment time)))
    (hNext : BddAbove (Set.range (pastSum increment (time + 1)))) :
    backwardWorkload increment (time + 1) =
      max 0 (backwardWorkload increment time + increment time) := by
  apply le_antisymm
  · apply ciSup_le
    intro n
    cases n with
    | zero =>
        simpa only [pastSum, Finset.range_zero, Finset.sum_empty] using
          (le_max_left (0 : ℝ) (backwardWorkload increment time + increment time))
    | succ n =>
        rw [pastSum_succ]
        exact (add_le_add (le_ciSup hBound n) le_rfl).trans (le_max_right _ _)
  · apply max_le
    · exact backwardWorkload_nonneg increment (time + 1) hNext
    · have h : backwardWorkload increment time ≤
          backwardWorkload increment (time + 1) - increment time := by
        apply ciSup_le
        intro n
        have hTerm := le_ciSup hNext (n + 1)
        rw [pastSum_succ] at hTerm
        change pastSum increment time n ≤ _
        change pastSum increment time n + increment time ≤
          backwardWorkload increment (time + 1) at hTerm
        linarith
      linarith

/-- The remote-past construction is measurable, not a chosen stationary law. -/
theorem measurable_backwardWorkload {Ω : Type*} [MeasurableSpace Ω]
    (increment : Ω → ℤ → ℝ) (hMeasurable : ∀ i, Measurable (fun ω => increment ω i))
    (time : ℤ) : Measurable (fun ω => backwardWorkload (increment ω) time) := by
  apply Measurable.iSup
  intro n
  exact Finset.measurable_sum _ (fun j _ => hMeasurable (time - 1 - j))

/-- Relabeling the input relabels the constructed workload. -/
theorem backwardWorkload_shift (increment : ℤ → ℝ) (shift time : ℤ) :
    backwardWorkload (fun i => increment (i + shift)) time =
      backwardWorkload increment (time + shift) := by
  unfold backwardWorkload
  apply congrArg iSup
  funext n
  unfold pastSum
  apply Finset.sum_congr rfl
  intro j _
  change increment (time - 1 - (j : ℤ) + shift) =
    increment (time + shift - 1 - (j : ℤ))
  congr 1
  omega

/-- Measurability of finite-time queue workload from measurable input and initial state. -/
theorem measurable_workload {Ω : Type*} [MeasurableSpace Ω]
    (increment : Ω → ℕ → ℝ) (initial : Ω → ℝ)
    (hIncrement : ∀ i, Measurable (fun ω => increment ω i))
    (hInitial : Measurable initial) (n : ℕ) :
    Measurable (fun ω => workload (increment ω) (initial ω) n) := by
  induction n with
  | zero => exact hInitial
  | succ n ih => exact measurable_const.max (ih.add (hIncrement n))

/-- The constructed backward workload gives the solution at every future arrival. -/
theorem workload_from_backward (increment : ℤ → ℝ)
    (hBound : ∀ time, BddAbove (Set.range (pastSum increment time))) (n : ℕ) :
    workload (fun k => increment k) (backwardWorkload increment 0) n =
      backwardWorkload increment n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [workload, ih]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (backwardWorkload_recursion increment (n : ℤ) (hBound _) (hBound _)).symm

/-- Joint stationarity of the constructed arrival-indexed workload follows
from stationarity of the input increments and measurability of the construction.
No stationary queue law is supplied as an assumption. -/
theorem backwardWorkload_stationary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (increment : Ω → ℤ → ℝ)
    (hStationary : ∀ shift : ℤ, IdentDistrib
      (fun ω => fun i : ℤ => increment ω (i + shift)) increment μ μ)
    (shift : ℤ) :
    IdentDistrib (fun ω => fun time : ℤ => backwardWorkload (increment ω) (time + shift))
      (fun ω => fun time : ℤ => backwardWorkload (increment ω) time) μ μ := by
  have hMap : Measurable (fun z : ℤ → ℝ => fun time : ℤ => backwardWorkload z time) := by
    apply measurable_pi_iff.mpr
    intro time
    exact measurable_backwardWorkload (fun z : ℤ → ℝ => z)
      (fun i => measurable_pi_apply i) time
  simpa only [Function.comp_def, backwardWorkload_shift] using
    (hStationary shift).comp hMap

/-- Every constructed arrival-epoch workload has the same distribution. -/
theorem backwardWorkload_identDistrib_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (increment : Ω → ℤ → ℝ)
    (hStationary : ∀ shift : ℤ, IdentDistrib
      (fun ω => fun i : ℤ => increment ω (i + shift)) increment μ μ)
    (time : ℤ) :
    IdentDistrib (fun ω => backwardWorkload (increment ω) time)
      (fun ω => backwardWorkload (increment ω) 0) μ μ := by
  simpa only [Function.comp_def, zero_add] using
    (backwardWorkload_stationary increment hStationary time).comp (measurable_pi_apply (0 : ℤ))

/-- Negative drift gives exact eventual coupling of any finite random initial
workload with the constructed stationary workload. Independence of the initial
workload and the input is not required. -/
theorem eventually_couple_backward_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (increment : Ω → ℤ → ℝ) (initial : Ω → ℝ)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ initial ω)
    (hBackward : ∀ᵐ ω ∂μ, ∀ time : ℤ, Tendsto (pastSum (increment ω) time) atTop atBot)
    (hForward : ∀ᵐ ω ∂μ, Tendsto (forwardSum (fun k => increment ω k)) atTop atBot) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      workload (fun k => increment ω k) (initial ω) n = backwardWorkload (increment ω) n := by
  filter_upwards [hNonneg, hBackward, hForward] with ω hInitial hPast hFuture
  have hBound : ∀ time, BddAbove (Set.range (pastSum (increment ω) time)) :=
    fun time => pastSum_bounded (increment ω) time (hPast time)
  have hZero := backwardWorkload_nonneg (increment ω) 0 (hBound 0)
  filter_upwards [eventually_couple (fun k => increment ω k) (initial ω)
    (backwardWorkload (increment ω) 0) hInitial hZero hFuture] with n hn
  exact hn.trans (workload_from_backward (increment ω) hBound n)

/-- Walrand-style convergence for the arrival-epoch workload: every measurable
finite nonnegative initial workload converges in distribution to the same
constructed workload law, given stationary input and forward/backward negative
drift. This is a single-queue theorem, not yet the continuous-time butterfly theorem. -/
theorem workload_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (increment : Ω → ℤ → ℝ) (initial : Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (fun ω => increment ω i))
    (hInitial : Measurable initial) (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ initial ω)
    (hStationary : ∀ shift : ℤ, IdentDistrib
      (fun ω => fun i : ℤ => increment ω (i + shift)) increment μ μ)
    (hBackward : ∀ᵐ ω ∂μ, ∀ time : ℤ, Tendsto (pastSum (increment ω) time) atTop atBot)
    (hForward : ∀ᵐ ω ∂μ, Tendsto (forwardSum (fun k => increment ω k)) atTop atBot) :
    TendstoInDistribution
      (fun n ω => workload (fun k => increment ω k) (initial ω) n) atTop
      (fun ω => backwardWorkload (increment ω) 0) (fun _ => μ) μ := by
  let X := fun n : ℕ => fun ω => backwardWorkload (increment ω) n
  let Y := fun n : ℕ => fun ω => workload (fun k => increment ω k) (initial ω) n
  let Z := fun ω => backwardWorkload (increment ω) 0
  have hIdent : ∀ n : ℕ, IdentDistrib (X n) Z μ μ :=
    fun n => backwardWorkload_identDistrib_zero increment hStationary n
  have hX : TendstoInDistribution X atTop Z (fun _ => μ) μ := by
    apply tendstoInDistribution_of_identDistrib (0 : ℕ)
    · intro n
      exact (hIdent 0).trans (hIdent n).symm
    · exact hIdent 0
  have hY : ∀ n, Measurable (Y n) := fun n =>
    measurable_workload _ initial (fun k => hMeasurable k) hInitial n
  have hXmeas : ∀ n, Measurable (X n) :=
    fun n => measurable_backwardWorkload increment hMeasurable n
  have hCoupling := eventually_couple_backward_ae increment initial hNonneg hBackward hForward
  have hDifference : ∀ᵐ ω ∂μ,
      Tendsto (fun n => Y n ω - X n ω) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hCoupling] with ω hω
    have hEq : (fun n => Y n ω - X n ω) =ᶠ[atTop] fun _ => (0 : ℝ) :=
      hω.mono (fun n hn => sub_eq_zero.mpr hn)
    exact tendsto_const_nhds.congr' hEq.symm
  have hMeasure : TendstoInMeasure μ (Y - X) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((hY n).sub (hXmeas n)).aestronglyMeasurable) hDifference
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y Z hX hMeasure
    (fun n => (hY n).aemeasurable)

/-- A negative limiting average gives the pathwise drift needed for coupling. -/
theorem drift_of_negative_average (sum : ℕ → ℝ) (mean : ℝ)
    (hMean : mean < 0)
    (hAverage : Tendsto (fun n => sum n / (n : ℝ)) atTop (𝓝 mean)) :
    Tendsto sum atTop atBot := by
  have hProduct := hAverage.neg_mul_atTop hMean
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply hProduct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- Integrable identically distributed, pairwise independent increments with
negative mean satisfy the forward drift condition almost surely. -/
theorem forward_drift_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hIntegrable : Integrable (X 0) μ)
    (hIndependent : Pairwise (fun i j => X i ⟂ᵢ[μ] X j))
    (hIdentical : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hMean : (∫ ω, X 0 ω ∂μ) < 0) :
    ∀ᵐ ω ∂μ, Tendsto (forwardSum (fun k => X k ω)) atTop atBot := by
  filter_upwards [strong_law_ae_real X hIntegrable hIndependent hIdentical] with ω hω
  exact drift_of_negative_average _ _ hMean hω

end Loynes
end ButterflyQueues
