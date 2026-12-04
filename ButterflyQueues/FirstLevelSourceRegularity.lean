module
public import ButterflyQueues.FirstLevelDepartureStreams
public import ButterflyQueues.FiniteQueueMeasurability
public import ButterflyQueues.TwoSidedMerge

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace ButterflyQueues.FirstLevelSourceRegularity
open StationaryFirstLevel FirstLevelDepartureStreams

theorem forward_arrival_average {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval) :
    ∀ᵐ sample ∂baseLaw rate p, ∀ phase : ℝ,
      Tendsto (fun n : ℕ => arrival sample phase (n : ℤ) / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) := by
  have := innovation_probability hr p
  have h := QueueInput.observable_average (innovationLaw rate p)
    (fun x : Innovation => (x.1 : ℝ)) (measurable_coe_nnreal_real.comp measurable_fst)
    (integrable_gap hr p) (fun n : ℕ => (n : ℤ)) (by
      intro i j h; change (i : ℤ) = (j : ℤ) at h; exact_mod_cast h)
  rw [integral_gap hr p] at h
  filter_upwards [h] with sample hSample
  intro phase
  have hZero : Tendsto (fun n : ℕ => phase / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hLimit := hSample.sub hZero
  simp only [sub_zero] at hLimit
  apply hLimit.congr'
  apply Eventually.of_forall
  intro n
  change (∑ k ∈ Finset.range n, ((sample (k : ℤ)).1 : ℝ)) / (n : ℝ) - phase / (n : ℝ) = _
  change (∑ k ∈ Finset.range n, ((sample (k : ℤ)).1 : ℝ)) / (n : ℝ) - phase / (n : ℝ) =
    (BilateralRenewal.anchor (gaps sample) (n : ℤ) - phase) / (n : ℝ)
  rw [BilateralRenewal.anchor_nat]
  change (∑ k ∈ Finset.range n, ((sample (k : ℤ)).1 : ℝ)) / (n : ℝ) - phase / (n : ℝ) =
    ((∑ k ∈ Finset.range n, ((sample (k : ℤ)).1 : ℝ)) - phase) / (n : ℝ)
  ring

def Regular (rate : ℝ≥0) (pair : Sample × ℝ) : Prop :=
  Tendsto (fun n : ℕ => arrival pair.1 pair.2 (n : ℤ) / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) ∧
  Tendsto (fun n : ℕ => arrival pair.1 pair.2 (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 (-(rate : ℝ)⁻¹)) ∧
  Tendsto (fun n : ℕ => arrival pair.1 pair.2 (n : ℤ)) atTop atTop ∧
  ∀ port, (∀ i, Tendsto (Loynes.pastSum (StationaryFirstLevel.increment port pair.1) i) atTop atBot) ∧
    BilateralSelection.Recurs (marks pair.1) port

theorem ae_regular {rate : ℝ≥0} (hr : 0 < rate) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ pair ∂samplingLaw rate p, Regular rate pair := by
  have hPorts : ∀ᵐ sample ∂baseLaw rate p, ∀ port,
      (∀ i, Tendsto (Loynes.pastSum (StationaryFirstLevel.increment port sample) i) atTop atBot) ∧
        BilateralSelection.Recurs (marks sample) port := by
    rw [ae_all_iff]
    intro port
    filter_upwards [backward_drift hr p hLoad port, routing_density hr p port true,
      routing_density hr p port false] with sample hStable hF hB
    exact ⟨hStable, routing_infinite_of_density _ _ (port_positive p hp hp' port) hF,
      routing_infinite_of_density _ _ (port_positive p hp hp' port) hB⟩
  apply ae_sampling_of_base hr p
  filter_upwards [forward_arrival_average hr p, backward_arrival_average hr p,
    forward_arrival_unbounded hr p, hPorts] with sample hF hB hFuture hPort
  intro phase
  exact ⟨hF phase, by simpa only [zero_sub] using hB phase 0, hFuture phase, hPort⟩

noncomputable def stream {rate : ℝ≥0} (hr : 0 < rate) (pair : Sample × ℝ)
    (hRegular : Regular rate pair) : TwoSidedMerge.Stream := by
  let a := arrival pair.1 pair.2
  have hMono : Monotone a := by
    intro i j hij
    have h := BilateralRenewal.anchor_monotone (gaps pair.1) hij
    change BilateralRenewal.anchor _ i - pair.2 ≤ BilateralRenewal.anchor _ j - pair.2
    linarith
  have hPast : ∀ t : ℝ, ∃ i : ℤ, a i < t := by
    have hLimit := Loynes.drift_of_negative_average _ (-(rate : ℝ)⁻¹)
      (neg_neg_of_pos (inv_pos.mpr (show 0 < (rate : ℝ) from hr))) hRegular.2.1
    intro t
    obtain ⟨n, hn⟩ := ((tendsto_atBot.mp hLimit) (t - 1)).exists
    exact ⟨-(n : ℤ), by change a (-(n : ℤ)) ≤ t - 1 at hn; linarith⟩
  have hFuture : ∀ t : ℝ, ∃ i : ℤ, t < a i := by
    intro t
    obtain ⟨n, hn⟩ := ((tendsto_atTop.mp hRegular.2.2.1) (t + 1)).exists
    exact ⟨(n : ℤ), by change t + 1 ≤ a (n : ℤ) at hn; linarith⟩
  refine ⟨a, hMono, ?_, hPast, hFuture⟩
  intro lo hi
  obtain ⟨i, hPastI⟩ := hPast lo
  obtain ⟨j, hj⟩ := hFuture hi
  apply (Set.finite_Icc i j).subset
  intro k hk
  constructor
  · by_contra h
    have hBound := hMono (show k ≤ i by omega)
    linarith [hk.1]
  · by_contra h
    have hBound := hMono (show j ≤ k by omega)
    linarith [hk.2]

end ButterflyQueues.FirstLevelSourceRegularity
