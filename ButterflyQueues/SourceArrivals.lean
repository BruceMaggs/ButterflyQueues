module
public import ButterflyQueues.PoissonInput

set_option linter.style.header false

/-!
# Independent external arrival streams and first-level drift

Construct positive-time external arrival sequences from exponential gaps.
They are almost surely increasing, locally finite, and have the expected
long-run average gap. Independent copies supply the butterfly's first-level
sources. Both output workloads have negative forward/backward drift and couple
with their remote-past constructions. These are source and arrival-epoch
results, not yet a stationary continuous-time network construction.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace ButterflyQueues.QueueInput

theorem integrable_gap {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    Integrable (fun x : ℝ × Bool => x.1) (innovationLaw rate p) :=
  (measurePreserving_fst (μ := expMeasure rate)
    (ν := bernoulliMeasure true false p)).integrable_comp_of_integrable
      (integrable_expMeasure_id hr)

theorem integral_gap {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    ∫ x, x.1 ∂innovationLaw rate p = rate⁻¹ := by
  have := isProbabilityMeasure_expMeasure hr
  change (∫ x : ℝ × Bool, x.1 ∂(expMeasure rate).prod
    (bernoulliMeasure true false p)) = _
  rw [integral_fun_fst (fun x : ℝ => x)]
  simp [measureReal_def, integral_expMeasure_id hr]

theorem gaps_ae_pos {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ ω ∂inputLaw (innovationLaw rate p), ∀ i : ℤ, 0 < (ω i).1 := by
  have := innovationLaw_probability hr p
  rw [ae_all_iff]
  intro i
  have hOne : ∀ᵐ x ∂innovationLaw rate p, 0 < x.1 :=
    (measurePreserving_fst (μ := expMeasure rate)
      (ν := bernoulliMeasure true false p)).quasiMeasurePreserving.ae (expMeasure_ae_pos hr)
  exact (coordinate_preserving (innovationLaw rate p) i).quasiMeasurePreserving.ae hOne

theorem gap_average {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ ω ∂inputLaw (innovationLaw rate p), Tendsto
      (fun n => Loynes.forwardSum (fun k => (ω (k : ℤ)).1) n / (n : ℝ))
      atTop (𝓝 rate⁻¹) := by
  have := innovationLaw_probability hr p
  have h := observable_average (innovationLaw rate p) Prod.fst measurable_fst
    (integrable_gap hr p) (fun n : ℕ => (n : ℤ)) (by exact_mod_cast Int.ofNat_injective)
  rw [integral_gap hr p] at h
  exact h

/-- The first external arrival waits for a strictly positive gap. Subsequent
gaps use labels 0, 1, ...; routing mark n is independent of its next gap. -/
def sourceArrival (ω : ℤ → ℝ × Bool) (n : ℕ) : ℝ :=
  (ω (-1)).1 + Loynes.forwardSum (fun k => (ω (k : ℤ)).1) n

theorem sourceArrival_succ (ω : ℤ → ℝ × Bool) (n : ℕ) :
    sourceArrival ω (n + 1) = sourceArrival ω n + (ω (n : ℤ)).1 := by
  simp [sourceArrival, Loynes.forwardSum, Finset.sum_range_succ, add_assoc]

theorem measurable_sourceArrival (n : ℕ) :
    Measurable (fun ω : ℤ → ℝ × Bool => sourceArrival ω n) := by
  exact (measurable_pi_apply (-1)).fst.add
    (Finset.measurable_sum _ (fun k _ => (measurable_pi_apply (k : ℤ)).fst))

theorem sourceArrival_strictMono (ω : ℤ → ℝ × Bool)
    (hPos : ∀ i, 0 < (ω i).1) : StrictMono (sourceArrival ω) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [sourceArrival_succ]
  exact lt_add_of_pos_right _ (hPos n)

theorem sourceArrival_nonneg (ω : ℤ → ℝ × Bool)
    (hPos : ∀ i, 0 < (ω i).1) (n : ℕ) : 0 ≤ sourceArrival ω n := by
  have hZero : 0 < sourceArrival ω 0 := by
    simpa [sourceArrival, Loynes.forwardSum] using hPos (-1)
  exact hZero.le.trans ((sourceArrival_strictMono ω hPos).monotone (Nat.zero_le n))

theorem sourceArrival_average {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ ω ∂inputLaw (innovationLaw rate p), Tendsto
      (fun n => sourceArrival ω n / (n : ℝ)) atTop (𝓝 rate⁻¹) := by
  filter_upwards [gap_average hr p] with ω hω
  have hFirst : Tendsto (fun n : ℕ => (ω (-1)).1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [sourceArrival, add_div, zero_add] using hFirst.add hω

theorem sourceArrival_tendsto_atTop {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ ω ∂inputLaw (innovationLaw rate p),
      Tendsto (sourceArrival ω) atTop atTop := by
  filter_upwards [sourceArrival_average hr p] with ω hω
  have hProduct := hω.pos_mul_atTop (inv_pos.mpr hr)
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply hProduct.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

theorem sourceArrival_locallyFinite {rate : ℝ} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ ω ∂inputLaw (innovationLaw rate p),
      ∀ t : ℝ, Set.Finite {n | sourceArrival ω n ≤ t} := by
  filter_upwards [sourceArrival_tendsto_atTop hr p] with ω hω
  intro t
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hω) (t + 1))
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra h
  have hLarge := hN n (Nat.le_of_not_gt h)
  have hSmall : sourceArrival ω n ≤ t := hn
  linarith

/-- Independent copies for all first-level switches (instantiate `ι` with
`Butterfly.Address d`). -/
noncomputable def externalInputLaw (ι : Type*) (rate : ℝ) (p : unitInterval) :
    Measure (ι → ℤ → ℝ × Bool) :=
  Measure.infinitePi (fun _ : ι => inputLaw (innovationLaw rate p))

theorem independent_sourceArrivals (ι : Type*) {rate : ℝ} (hr : 0 < rate)
    (p : unitInterval) :
    iIndepFun (fun i : ι => fun ω : ι → ℤ → ℝ × Bool => sourceArrival (ω i))
      (externalInputLaw ι rate p) := by
  have := innovationLaw_probability hr p
  exact iIndepFun_infinitePi (fun _ => measurable_pi_iff.mpr measurable_sourceArrival)

theorem external_arrivals_regular (ι : Type*) [Countable ι] {rate : ℝ} (hr : 0 < rate)
    (p : unitInterval) :
    ∀ᵐ ω ∂externalInputLaw ι rate p, ∀ i : ι,
      StrictMono (sourceArrival (ω i)) ∧
      (∀ n, 0 ≤ sourceArrival (ω i) n) ∧
      (∀ t : ℝ, Set.Finite {n | sourceArrival (ω i) n ≤ t}) ∧
      Tendsto (fun n => sourceArrival (ω i) n / (n : ℝ)) atTop (𝓝 rate⁻¹) := by
  have := innovationLaw_probability hr p
  rw [ae_all_iff]
  intro i
  have hRegular : ∀ᵐ stream ∂inputLaw (innovationLaw rate p),
      StrictMono (sourceArrival stream) ∧
      (∀ n, 0 ≤ sourceArrival stream n) ∧
      (∀ t : ℝ, Set.Finite {n | sourceArrival stream n ≤ t}) ∧
      Tendsto (fun n => sourceArrival stream n / (n : ℝ)) atTop (𝓝 rate⁻¹) := by
    filter_upwards [gaps_ae_pos hr p, sourceArrival_locallyFinite hr p,
      sourceArrival_average hr p] with stream hPos hFinite hMean
    exact ⟨sourceArrival_strictMono stream hPos, sourceArrival_nonneg stream hPos,
      hFinite, hMean⟩
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => inputLaw (innovationLaw rate p)) i).quasiMeasurePreserving.ae hRegular

/-- The actual source product law supplies both drift hypotheses for either
output at every first-level switch. -/
theorem external_output_drifts (ι : Type*) [Countable ι] {rate : ℝ} (hr : 0 < rate)
    (p : unitInterval) (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ ω ∂externalInputLaw ι rate p, ∀ i : ι, ∀ port : Bool,
      (∀ time : ℤ, Tendsto (Loynes.pastSum (fun k => netInput port (ω i k)) time)
        atTop atBot) ∧
      Tendsto (Loynes.forwardSum (fun k => netInput port (ω i (k : ℤ)))) atTop atBot := by
  have := innovationLaw_probability hr p
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro port
  have hOne : ∀ᵐ stream ∂inputLaw (innovationLaw rate p),
      (∀ time : ℤ, Tendsto (Loynes.pastSum (fun k => netInput port (stream k)) time)
        atTop atBot) ∧
      Tendsto (Loynes.forwardSum (fun k => netInput port (stream (k : ℤ)))) atTop atBot :=
    (observable_backward_drift (innovationLaw rate p) (netInput port)
      (measurable_netInput port) (integrable_netInput hr p port)
      (netInput_mean_neg hr p hLoad port)).and
    (observable_forward_drift (innovationLaw rate p) (netInput port)
      (measurable_netInput port) (integrable_netInput hr p port)
      (netInput_mean_neg hr p hLoad port))
  exact (measurePreserving_eval_infinitePi
    (fun _ : ι => inputLaw (innovationLaw rate p)) i).quasiMeasurePreserving.ae hOne

theorem external_output_couples (ι : Type*) [Countable ι] {rate : ℝ} (hr : 0 < rate)
    (p : unitInterval) (hLoad : rate * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (initial : (ι → ℤ → ℝ × Bool) → ι → Bool → ℝ)
    (hInitial : ∀ᵐ ω ∂externalInputLaw ι rate p, ∀ i port, 0 ≤ initial ω i port) :
    ∀ᵐ ω ∂externalInputLaw ι rate p, ∀ i : ι, ∀ port : Bool, ∀ᶠ n in atTop,
      Loynes.workload (fun k => netInput port (ω i (k : ℤ))) (initial ω i port) n =
        Loynes.backwardWorkload (fun k => netInput port (ω i k)) n := by
  filter_upwards [external_output_drifts ι hr p hLoad, hInitial] with ω hDrift hNonneg
  intro i port
  have hBound := fun time => Loynes.pastSum_bounded _ time ((hDrift i port).1 time)
  have hZero := Loynes.backwardWorkload_nonneg _ 0 (hBound 0)
  filter_upwards [Loynes.eventually_couple _ (initial ω i port)
    (Loynes.backwardWorkload (fun k => netInput port (ω i k)) 0)
    (hNonneg i port) hZero (hDrift i port).2] with n hn
  exact hn.trans (Loynes.workload_from_backward _ hBound n)

end ButterflyQueues.QueueInput
