module
public import ButterflyQueues.BoundaryQueueCoupling
public import ButterflyQueues.BoundaryInputs
public import ButterflyQueues.FirstLevelSourceRegularity
public import ButterflyQueues.MarkedWorkload

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace ButterflyQueues.BoundarySource
open TailCoupling RoutedQueueRestriction FirstLevelDepartureStreams StationaryFirstLevel

noncomputable def external (pair : Sample × ℝ) (n : ℕ) : ℝ :=
  arrival pair.1 pair.2 (timeCut (arrival pair.1 pair.2) 0 + (n : ℤ))

theorem measurable_external (n : ℕ) : Measurable (fun pair : Sample × ℝ => external pair n) := by
  have ha (i : ℤ) : Measurable (fun pair : Sample × ℝ => arrival pair.1 pair.2 i) :=
    (BilateralRenewal.measurable_anchor i |>.comp (measurable_gaps.comp measurable_fst)).sub measurable_snd
  exact BilateralSelection.measurable_integer_eval _ ha _
    ((measurable_timeCut _ ha 0).add measurable_const)

def Good (rate : ℝ≥0) (active : Bool) (pair : Sample × ℝ) : Prop :=
  (Tendsto (fun n : ℕ => arrival pair.1 pair.2 (n : ℤ) / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) ∧
  Tendsto (fun n : ℕ => arrival pair.1 pair.2 (-(n : ℤ)) / (n : ℝ)) atTop (𝓝 (-(rate : ℝ)⁻¹)) ∧
  Tendsto (fun n : ℕ => arrival pair.1 pair.2 (n : ℤ)) atTop atTop) ∧
  (∀ i, Tendsto (Loynes.pastSum (StationaryFirstLevel.increment active pair.1) i) atTop atBot) ∧
  (∀ i : ℤ, (pair.1 i).2 = active)

theorem ae_good {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (active : Bool) :
    ∀ᵐ pair ∂samplingLaw rate (BoundaryInputs.routingParameter active), Good rate active pair := by
  apply ae_sampling_of_base hr (BoundaryInputs.routingParameter active)
  filter_upwards [FirstLevelSourceRegularity.forward_arrival_average hr _,
    backward_arrival_average hr _, forward_arrival_unbounded hr _,
    backward_drift hr _ ((BoundaryInputs.load_iff rate active).mpr hRate) active,
    BoundaryInputs.ae_marks_constant hr active] with sample hF hB hU hS hM
  intro phase
  exact ⟨⟨hF phase, by simpa only [zero_sub] using hB phase 0, hU phase⟩, hS, hM⟩

theorem constant_index (marks : ℤ → Bool) (active : Bool) (h : ∀ i, marks i = active) (i : ℤ) :
    BilateralSelection.index marks active i = i := by
  by_cases hi : 0 ≤ i
  · simp only [BilateralSelection.index, hi, ↓reduceIte, h, Nat.nth_true,
      Int.toNat_of_nonneg hi]
  · simp only [BilateralSelection.index, hi, ↓reduceIte, h, Nat.nth_true]
    omega

noncomputable def stream {active : Bool} {rate : ℝ≥0} (hr : 0 < rate) (pair : Sample × ℝ)
    (hRegular : Good rate active pair) : TwoSidedMerge.Stream := by
  let a := arrival pair.1 pair.2
  have hMono : Monotone a := by
    intro i j hij
    have h := BilateralRenewal.anchor_monotone (gaps pair.1) hij
    change BilateralRenewal.anchor _ i - pair.2 ≤ BilateralRenewal.anchor _ j - pair.2
    linarith
  have hPast : ∀ t : ℝ, ∃ i : ℤ, a i < t := by
    have hLimit := Loynes.drift_of_negative_average _ (-(rate : ℝ)⁻¹)
      (neg_neg_of_pos (inv_pos.mpr (show 0 < (rate : ℝ) from hr))) hRegular.1.2.1
    intro t
    obtain ⟨n, hn⟩ := ((tendsto_atBot.mp hLimit) (t - 1)).exists
    exact ⟨-(n : ℤ), by change a (-(n : ℤ)) ≤ t - 1 at hn; linarith⟩
  have hFuture : ∀ t : ℝ, ∃ i : ℤ, t < a i := by
    intro t
    obtain ⟨n, hn⟩ := ((tendsto_atTop.mp hRegular.1.2.2) (t + 1)).exists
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


theorem regular_queue {rate : ℝ≥0} (hr : 0 < rate) (active : Bool)
    (pair : Sample × ℝ) (hg : Good rate active pair) :
    ∃ q : BoundaryQueueCoupling.Queue,
      positive q.arrival = external pair ∧
      TwoSidedMerge.Separated q.departure.time ∧
      (∀ t, bilateralWorkload q.arrival.time q.departure.time t =
        MarkedWorkload.workload (StationaryFirstLevel.state pair active) t) ∧
      TwoSidedMerge.countingMeasure q.departure =
        (StationaryFirstLevel.state pair active).map MarkedCampbell.departureEpoch ∧
      Tendsto (fun n => external pair n / (n : ℝ)) atTop (𝓝 (rate : ℝ)⁻¹) := by
  let a := stream hr pair hg
  let m := marks pair.1
  have hm (i : ℤ) : m i = active := hg.2.2 i
  have hRec : BilateralSelection.Recurs m active := by
    constructor <;> simpa only [hm, Set.ofPred_true] using Set.infinite_univ
  have hStable : RoutedFifo.Stable a.time m active := by
    intro i
    change Tendsto (Loynes.pastSum (RoutedFifo.increment (arrival pair.1 pair.2) m active) i) atTop atBot
    rw [increment_eq]
    exact hg.2.1 i
  let q : BoundaryQueueCoupling.Queue :=
    { arrival := selected a m active hRec
      departure := departureStream a m active hStable hRec
      release := release a m active hStable hRec
      recursion := RoutedFifo.selectedDeparture_recursion a.time m active a.ordered hStable hRec }
  have hATime : q.arrival.time = arrival pair.1 pair.2 := by
    funext i
    change a.time (BilateralSelection.index m active i) = a.time i
    rw [constant_index m active hm]
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · unfold positive external
    rw [hATime]
  · exact RoutedFifo.separated_selectedDeparture a.time m active
      (fun i => Loynes.pastSum_bounded _ i (hStable i)) hRec
  · intro t
    exact (MarkedWorkload.firstLevel_workload_eq pair.1 pair.2 active hRec hg.2.1 t).symm
  · exact countingMeasure_eq_output pair.1 pair.2 active hRec hg.2.1
  · exact forward_average_int_shift _ _ hg.1.1 (timeCut (arrival pair.1 pair.2) 0)

end ButterflyQueues.BoundarySource
