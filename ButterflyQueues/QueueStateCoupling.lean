module
public import ButterflyQueues.DownstreamCoupling

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ButterflyQueues.TailCoupling

/-- Real-time unfinished work. Under unit-work FIFO service, the last
already-arrived job's scheduled departure determines the clearance time.
The extended nonnegative codomain also defines this off regular sample paths. -/
noncomputable def queueWorkload (a : ℕ → ℝ) (clearance t : ℝ) : ℝ≥0∞ :=
  max (ENNReal.ofReal (clearance - t))
    (⨆ n : ℕ, if a n ≤ t then
      ENNReal.ofReal (FifoInitialState.departure a clearance n - t) else 0)

def prefixBound (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (prefixBound f k) (f k)

theorem le_prefixBound (f : ℕ → ℝ) (k n : ℕ) (hn : n < k) : f n ≤ prefixBound f k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h : n < k
      · exact (ih h).trans (le_max_left _ _)
      · have hEq : n = k := by omega
        subst n
        exact le_max_right _ _

theorem iSup_drop_zero (f : ℕ → ℝ≥0∞) (k : ℕ) (h : ∀ n < k, f n = 0) :
    (⨆ n, f n) = ⨆ n, f (n + k) := by
  apply le_antisymm
  · apply iSup_le
    intro n
    by_cases hn : n < k
    · rw [h n hn]
      exact bot_le
    · have hEq : n - k + k = n := Nat.sub_add_cancel (by omega)
      simpa only [hEq] using (le_iSup (fun m => f (m + k)) (n - k))
  · exact iSup_le (fun n => le_iSup f (n + k))

theorem queueWorkload_drop (a : ℕ → ℝ) (clearance t : ℝ) (k : ℕ)
    (hc : clearance ≤ t)
    (hDeparted : ∀ n < k, FifoInitialState.departure a clearance n ≤ t) :
    queueWorkload a clearance t =
      ⨆ n : ℕ, if a (n + k) ≤ t then
        ENNReal.ofReal (FifoInitialState.departure a clearance (n + k) - t) else 0 := by
  dsimp only [queueWorkload]
  rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hc), max_eq_right (show (0 : ℝ≥0∞) ≤ _ from zero_le)]
  apply iSup_drop_zero
  intro n hn
  split_ifs
  · exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hDeparted n hn))
  · rfl

/-- Common arrival and departure tails imply exact real-time workload
coupling once both finite prefixes and initial workloads have cleared. -/
theorem queueWorkload_eventually_eq_of_tails (a b : ℕ → ℝ) (first second : ℝ)
    (i j : ℕ) (hArrival : drop a i = drop b j)
    (hDeparture : drop (FifoInitialState.departure a first) i =
      drop (FifoInitialState.departure b second) j) :
    ∀ᶠ t : ℝ in atTop, queueWorkload a first t = queueWorkload b second t := by
  let bound := max (max first second)
    (max (prefixBound (FifoInitialState.departure a first) i)
      (prefixBound (FifoInitialState.departure b second) j))
  filter_upwards [eventually_ge_atTop bound] with t ht
  have hFirst : first ≤ t := (le_max_left first second).trans ((le_max_left _ _).trans ht)
  have hSecond : second ≤ t := (le_max_right first second).trans ((le_max_left _ _).trans ht)
  have hA : ∀ n < i, FifoInitialState.departure a first n ≤ t := by
    intro n hn
    exact (le_prefixBound _ i n hn).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have hB : ∀ n < j, FifoInitialState.departure b second n ≤ t := by
    intro n hn
    exact (le_prefixBound _ j n hn).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  rw [queueWorkload_drop a first t i hFirst hA, queueWorkload_drop b second t j hSecond hB]
  congr 1
  funext n
  rw [show a (n + i) = b (n + j) from congrFun hArrival n,
    show FifoInitialState.departure a first (n + i) =
      FifoInitialState.departure b second (n + j) from congrFun hDeparture n]

theorem queueWorkload_eventually_eq (a b : ℕ → ℝ) (first second mean : ℝ)
    (h : Equivalent a b) (hLoad : 1 < mean)
    (hMean : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    ∀ᶠ t : ℝ in atTop, queueWorkload a first t = queueWorkload b second t := by
  obtain ⟨i, j, hij⟩ := h
  have hD := FifoInitialState.eventually_departure_eq_of_equal_tails a b first second i j
    (congrFun hij) mean hLoad (BilateralRates.average_add a mean hMean i)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hD
  apply queueWorkload_eventually_eq_of_tails a b first second (k + i) (k + j)
  · funext n
    simpa only [drop, Nat.add_assoc] using congrFun hij (n + k)
  · funext n
    simpa only [drop, Nat.add_assoc] using hk (n + k) (Nat.le_add_left k n)

noncomputable def networkWorkload (d : ℕ) (first second : Fin d → InitialLayer d)
    (marks : Fin d → Marks d) (external : Inputs d × Inputs d) (side : Bool) (t : ℝ)
    (arc : Butterfly.Arc d) : ℝ≥0∞ :=
  let x := network d first second marks external arc.1.val (Nat.le_of_lt arc.1.isLt)
  if side then queueWorkload
    (fun n => x.2 arc.2.1 (Nat.nth
      (fun k => coupledMarks (x.1 arc.2.1) (x.2 arc.2.1) (marks arc.1 arc.2.1) k = arc.2.2) n))
    (second arc.1 arc.2.1 arc.2.2).clearance t
  else queueWorkload
    (fun n => x.1 arc.2.1 (Nat.nth (fun k : ℕ => marks arc.1 arc.2.1 (k : ℤ) = arc.2.2) n))
    (first arc.1 arc.2.1 arc.2.2).clearance t

/-- A common finite real time suffices for all queues in the finite butterfly.
This is stronger than separate marginal convergence or event-index coupling. -/
theorem networkWorkload_eventually_eq (d : ℕ) (first second : Fin d → InitialLayer d)
    (marks : Fin d → Marks d) (external : Inputs d × Inputs d) (mean p : ℝ)
    (hp : 0 < p) (hpOne : p < 1) (hLoad : max p (1 - p) < mean)
    (hGood : Good external mean) (hDensity : ∀ stage, Densities (marks stage) p) :
    ∀ᶠ t : ℝ in atTop, ∀ arc : Butterfly.Arc d,
      networkWorkload d first second marks external false t arc =
        networkWorkload d first second marks external true t arc := by
  apply Filter.eventually_all.mpr
  intro arc
  let x := network d first second marks external arc.1.val (Nat.le_of_lt arc.1.isLt)
  have hX : Good x mean := network_good d first second marks external mean p
    hp hpOne hLoad hGood hDensity arc.1.val (Nat.le_of_lt arc.1.isLt)
  let a := x.1 arc.2.1
  let b := x.2 arc.2.1
  let m := fun n : ℕ => marks arc.1 arc.2.1 (n : ℤ)
  let r := coupledMarks a b (marks arc.1 arc.2.1)
  let port := arc.2.2
  let q := if port then p else 1 - p
  have hq : 0 < q := by dsimp [q]; split_ifs <;> linarith
  have hPortLoad : q < mean := by
    dsimp [q]
    split_ifs
    · exact (le_max_left _ _).trans_lt hLoad
    · exact (le_max_right _ _).trans_lt hLoad
  have hD : Tendsto (fun n => (Nat.count (fun k => m k = port) n : ℝ) / (n : ℝ))
      atTop (𝓝 q) := hDensity arc.1 arc.2.1 port
  have hInfinite := routing_infinite_of_density _ q hq
    (density_drop m port q (alignment a b).1 hD)
  have hSelected : Equivalent (fun n => a (Nat.nth (fun k => m k = port) n))
      (fun n => b (Nat.nth (fun k => r k = port) n)) :=
    ⟨_, _, selected_tails a b m r _ _ (alignment_spec a b (hX arc.2.1).1)
      (coupledMarks_align a b (marks arc.1 arc.2.1)) port hInfinite⟩
  have hMean := selectedArrival_average a _ mean q hq (hX arc.2.1).2 hD
  have hLoadQueue : 1 < mean * q⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (lt_div_iff₀ hq).mpr (show 1 * q < mean by simpa using hPortLoad)
  exact queueWorkload_eventually_eq _ _ (first arc.1 arc.2.1 port).clearance
    (second arc.1 arc.2.1 port).clearance (mean * q⁻¹) hSelected hLoadQueue hMean

theorem measurable_queueWorkload {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → ℕ → ℝ) (clearance : Ω → ℝ) (t : ℝ)
    (ha : ∀ n, Measurable (fun ω => a ω n)) (hc : Measurable clearance) :
    Measurable (fun ω => queueWorkload (a ω) (clearance ω) t) := by
  apply Measurable.max (ENNReal.measurable_ofReal.comp (hc.sub_const t))
  apply Measurable.iSup
  intro n
  exact Measurable.ite (measurableSet_le (ha n) measurable_const)
    (ENNReal.measurable_ofReal.comp ((FifoInitialState.measurable_departure a clearance ha hc n).sub_const t))
    measurable_const

theorem queueWorkload_ne_top_of_average (a : ℕ → ℝ) (clearance t mean : ℝ)
    (hMean : 0 < mean) (h : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 mean)) :
    queueWorkload a clearance t ≠ ⊤ := by
  have hProduct := h.pos_mul_atTop hMean
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hTimes : Tendsto a atTop atTop := by
    apply hProduct.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_atTop.mp hTimes) (t + 1))
  let bound := max clearance (prefixBound (FifoInitialState.departure a clearance) k)
  have hBound : queueWorkload a clearance t ≤ ENNReal.ofReal (bound - t) := by
    apply max_le
    · exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (le_max_left _ _) t)
    · apply iSup_le
      intro n
      split_ifs with hn
      · have hSmall : n < k := by
          by_contra hNot
          have hLarge := hk n (by omega)
          linarith
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
          ((le_prefixBound _ k n hSmall).trans (le_max_right _ _)) t)
      · exact zero_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound

/-- The final probability step for a joint stationary comparator. The
stationarity premise concerns the whole vector, not just each queue's marginal. -/
theorem tendstoInDistribution_of_stationary_coupling
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x y : ℕ → Ω → ι → ℝ) (z : Ω → ι → ℝ)
    (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (hStationary : ∀ n, IdentDistrib (y n) z μ μ)
    (hCouple : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, x n ω = y n ω) :
    TendstoInDistribution x atTop z (fun _ => μ) μ := by
  have hY : TendstoInDistribution y atTop z (fun _ => μ) μ := by
    apply tendstoInDistribution_of_identDistrib (0 : ℕ)
    · intro n
      exact (hStationary 0).trans (hStationary n).symm
    · exact hStationary 0
  have hDifference : ∀ᵐ ω ∂μ,
      Tendsto (fun n => x n ω - y n ω) atTop (𝓝 (0 : ι → ℝ)) := by
    filter_upwards [hCouple] with ω hω
    have hZero : (fun n => x n ω - y n ω) =ᶠ[atTop] fun _ => (0 : ι → ℝ) :=
      hω.mono (fun n hn => sub_eq_zero.mpr hn)
    exact tendsto_const_nhds.congr' hZero.symm
  have hMeasure : TendstoInMeasure μ (x - y) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((hx n).sub (hy n)).aestronglyMeasurable) hDifference
  exact tendstoInDistribution_of_tendstoInMeasure_sub x z hY hMeasure
    (fun n => (hx n).aemeasurable)

noncomputable def realNetworkWorkload (d : ℕ) (first second : Fin d → InitialLayer d)
    (marks : Fin d → Marks d) (external : Inputs d × Inputs d) (side : Bool) (t : ℝ) :
    Butterfly.Arc d → ℝ :=
  fun arc => (networkWorkload d first second marks external side t arc).toReal

/-- Once a law-correct stationary comparison is supplied, the pathwise
butterfly coupling gives joint convergence along every sequence of real times
tending to infinity. Constructing that stationary comparison is an explicit
premise, not assumed by the deterministic coupling theorems. -/
theorem network_convergence_of_stationary_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (first second : Ω → Fin d → InitialLayer d)
    (marks : Ω → Fin d → Marks d) (external : Ω → Inputs d × Inputs d)
    (mean p : ℝ) (hp : 0 < p) (hpOne : p < 1) (hLoad : max p (1 - p) < mean)
    (hGood : ∀ᵐ ω ∂μ, Good (external ω) mean)
    (hDensity : ∀ᵐ ω ∂μ, ∀ stage, Densities (marks ω stage) p)
    (time : ℕ → ℝ) (hTime : Tendsto time atTop atTop)
    (z : Ω → Butterfly.Arc d → ℝ)
    (hMeasurable : ∀ side n, Measurable (fun ω =>
      realNetworkWorkload d (first ω) (second ω) (marks ω) (external ω) side (time n)))
    (hStationary : ∀ n, IdentDistrib (fun ω =>
      realNetworkWorkload d (first ω) (second ω) (marks ω) (external ω) true (time n)) z μ μ) :
    TendstoInDistribution (fun n ω =>
      realNetworkWorkload d (first ω) (second ω) (marks ω) (external ω) false (time n))
      atTop z (fun _ => μ) μ := by
  apply tendstoInDistribution_of_stationary_coupling _ _ z
    (hMeasurable false) (hMeasurable true) hStationary
  filter_upwards [hGood, hDensity] with ω hω hD
  have hCouple := networkWorkload_eventually_eq d (first ω) (second ω) (marks ω)
    (external ω) mean p hp hpOne hLoad hω hD
  filter_upwards [hTime.eventually hCouple] with n hn
  funext arc
  exact congrArg ENNReal.toReal (hn arc)

end ButterflyQueues.TailCoupling
