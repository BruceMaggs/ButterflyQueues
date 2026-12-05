module
public import ButterflyQueues.JourneyPopulation
public import ButterflyQueues.PacketDurationReward
public import ButterflyQueues.LCFSArrivalMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.JourneyPalmMean
open Butterfly StationaryPacketHistory JourneyPopulation
variable {rate : NNReal} {p : unitInterval}
variable (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
  (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)

theorem process_population (n : ℕ) (hn : n < k + 1) (root : Address (k + 1) × Bool) (t : ℝ) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure,
      population ((NativeCumulativeDelay.process k hr hp hp' hLoad n hn root).events sample) t =
        ∫⁻ packet, LittleLaw.presentAt t
          (elapsedMark hr hp hp' hLoad n hn sample root packet)
          ∂(native hr hp hp' hLoad n hn).events sample 0 root := by
  filter_upwards [NativeCumulativeDelay.process_events_ae k hr hp hp' hLoad n hn root] with sample hSample
  rw [hSample, population]
  exact lintegral_map (measurable_presence t) (measurable_elapsedMark hr hp hp' hLoad n hn sample root)

theorem weighted_mean_eq_prefix (n : ℕ) (hn : n < k + 1) :
    (∑ root : Address (k + 1) × Bool,
      (RoutedPoissonSourceLaw.portRate rate p root.2 : ENNReal) *
        (NativeCumulativeDelay.process k hr hp hp' hLoad n hn root).meanDelay) =
      ∫⁻ sample, prefixPopulation hr hp hp' hLoad n hn sample 0
        ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure := by
  let P := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure
  let proc := NativeCumulativeDelay.process k hr hp hp' hLoad n hn
  have hEach (root : Address (k + 1) × Bool) : Measurable (fun sample => population ((proc root).events sample) 0) :=
    (measurable_population 0).comp (proc root).measurable_events
  calc
    _ = ∑ root : Address (k + 1) × Bool, ∫⁻ sample, population ((proc root).events sample) 0 ∂P := by
      apply Finset.sum_congr rfl
      intro root _
      rw [(proc root).little_law, NativeCumulativeDelay.process_rate]
    _ = ∫⁻ sample, ∑ root : Address (k + 1) × Bool, population ((proc root).events sample) 0 ∂P :=
      (lintegral_finsetSum _ (fun root _ => hEach root)).symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun root => process_population k hr hp hp' hLoad n hn root 0),
        rootPopulation_eq_prefix hr hp hp' hLoad k n hn 0] with sample hEach hPrefix
      rw [← hPrefix, rootPopulation]
      apply Finset.sum_congr rfl
      intro root _
      exact hEach root

def retainedPopulation (n : ℕ) (hn : n < k + 1)
    (sample : (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.Sample) : ENNReal :=
  ∑ level ∈ Finset.range (n + 1), ∑ q : Address (k + 1) × Bool,
    population ((native hr hp hp' hLoad k (by omega)).events sample level q) 0

theorem prefix_mean_eq_retained (n : ℕ) (hn : n < k + 1) :
    (∫⁻ sample, prefixPopulation hr hp hp' hLoad n hn sample 0
      ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure) =
    ∫⁻ sample, retainedPopulation k hr hp hp' hLoad n hn sample
      ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.measure := by
  have hm (m : ℕ) (hm : m < k + 1) (level : ℕ) (q : Address (k + 1) × Bool) :
      Measurable (fun sample => population ((native hr hp hp' hLoad m hm).events sample level q) 0) :=
    (measurable_population 0).comp ((native hr hp hp' hLoad m hm).measurable_events level q)
  have hSum (m : ℕ) (hm : m < k + 1) (level : ℕ) :
      Measurable (fun sample => ∑ q : Address (k + 1) × Bool,
        population ((native hr hp hp' hLoad m hm).events sample level q) 0) := by
    fun_prop
  simp only [prefixPopulation, retainedPopulation]
  rw [lintegral_finsetSum _ (fun level _ => hSum n hn level),
    lintegral_finsetSum _ (fun level _ => hSum k (by omega) level)]
  apply Finset.sum_congr rfl
  intro level hLevel
  rw [lintegral_finsetSum _ (fun q _ => hm n hn level q),
    lintegral_finsetSum _ (fun q _ => hm k (by omega) level q)]
  apply Finset.sum_congr rfl
  intro q _
  change (∫⁻ sample, ∫⁻ packet, LittleLaw.presentAt 0 packet ∂
    (native hr hp hp' hLoad n hn).events sample level q
      ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad n hn).reference.base.measure) = _
  rw [← Measure.lintegral_bind ((native hr hp hp' hLoad n hn).measurable_events level q).aemeasurable
    (measurable_presence 0).aemeasurable]
  change (∫⁻ packet, LittleLaw.presentAt 0 packet ∂
    (native hr hp hp' hLoad n hn).intensity _ level q) = _
  rw [← NativePacketMarginals.prefix_intensity hr hp hp' hLoad n k hn (by omega) (by omega)
    level (by have := Finset.mem_range.mp hLevel; omega) q]
  exact Measure.lintegral_bind ((native hr hp hp' hLoad k (by omega)).measurable_events level q).aemeasurable
    (measurable_presence 0).aemeasurable

theorem retained_eq_occupation (n : ℕ) (hn : n < k + 1) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.measure,
      retainedPopulation k hr hp hp' hLoad n hn sample =
        StationaryPrefixRecurrence.occupation k hr hp hp' hLoad (n + 1) (by omega) sample := by
  filter_upwards [(native hr hp hp' hLoad k (by omega)).accounting 0] with sample hSample
  unfold retainedPopulation StationaryPrefixRecurrence.occupation ClippedPopulation.population
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro level _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fintype.sum_bool]
  rw [hSample level.val (by rw [NativeFifoHistory.reference_length]; omega) (v, true),
    hSample level.val (by rw [NativeFifoHistory.reference_length]; omega) (v, false)]
  exact add_comm _ _

theorem weighted_mean_eq_stationary_prefix (n : ℕ) (hn : n < k + 1) :
    (∑ root : Address (k + 1) × Bool,
      (RoutedPoissonSourceLaw.portRate rate p root.2 : ENNReal) *
        (NativeCumulativeDelay.process k hr hp hp' hLoad n hn root).meanDelay) =
      StationaryPrefixRecurrence.mean k hr hp hp' hLoad (n + 1) (by omega) := by
  rw [weighted_mean_eq_prefix, prefix_mean_eq_retained]
  exact lintegral_congr_ae (retained_eq_occupation k hr hp hp' hLoad n hn)

def totalRate : ENNReal := (Fintype.card (Address (k + 1)) : ENNReal) * (rate : ENNReal)

theorem totalRate_ne_zero (hPositive : 0 < rate) : totalRate k (rate := rate) ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast Fintype.card_ne_zero
  · exact_mod_cast ne_of_gt hPositive

theorem totalRate_ne_top : totalRate k (rate := rate) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top

theorem sum_rates : (∑ root : Address (k + 1) × Bool,
    (RoutedPoissonSourceLaw.portRate rate p root.2 : ENNReal)) = totalRate k (rate := rate) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp_rw [add_comm (RoutedPoissonSourceLaw.portRate rate p true : ENNReal), NativeRateCalibration.port_rates_sum]
  simp [totalRate]

def durationLaw (n : ℕ) (hn : n < k + 1) : Measure NNReal :=
  (totalRate k (rate := rate))⁻¹ • Measure.sum (fun root : Address (k + 1) × Bool =>
    (RoutedPoissonSourceLaw.portRate rate p root.2 : ENNReal) •
      (NativeCumulativeDelay.process k hr hp hp' hLoad n hn root).palmDuration)

theorem durationLaw_probability (n : ℕ) (hn : n < k + 1) :
    IsProbabilityMeasure (durationLaw k hr hp hp' hLoad n hn) := by
  letI (root : Address (k + 1) × Bool) : IsProbabilityMeasure
      (NativeCumulativeDelay.process k hr hp hp' hLoad n hn root).palmDuration :=
    (NativeCumulativeDelay.process k hr hp hp' hLoad n hn root).palmDuration_probability
  constructor
  simp only [durationLaw, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
    measure_univ, mul_one, tsum_fintype]
  rw [sum_rates]
  exact ENNReal.inv_mul_cancel (totalRate_ne_zero k hr) (totalRate_ne_top k)

def meanDelay (n : ℕ) (hn : n < k + 1) : ENNReal :=
  ∫⁻ duration : NNReal, (duration : ENNReal) ∂durationLaw k hr hp hp' hLoad n hn

theorem physical_little_law (n : ℕ) (hn : n < k + 1) :
    totalRate k (rate := rate) * meanDelay k hr hp hp' hLoad n hn =
      StationaryPrefixRecurrence.mean k hr hp hp' hLoad (n + 1) (by omega) := by
  rw [meanDelay, durationLaw, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (totalRate_ne_zero k hr) (totalRate_ne_top k), one_mul,
    lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, tsum_fintype]
  exact weighted_mean_eq_stationary_prefix k hr hp hp' hLoad n hn

theorem expected_delay_recurrence (n : ℕ) (hn : n + 1 < k + 1) :
    meanDelay k hr hp hp' hLoad (n + 1) hn ≤
      StationaryPrefixRecurrence.nodeBound rate p / (rate : ENNReal) +
        meanDelay k hr hp hp' hLoad n (by omega) := by
  apply (ENNReal.mul_le_mul_iff_right (totalRate_ne_zero k hr) (totalRate_ne_top k)).mp
  rw [mul_add, physical_little_law, physical_little_law]
  have hCancel : totalRate k (rate := rate) *
      (StationaryPrefixRecurrence.nodeBound rate p / (rate : ENNReal)) =
      ∑ _v : Address (k + 1), StationaryPrefixRecurrence.nodeBound rate p := by
    rw [totalRate, div_eq_mul_inv]
    calc
      _ = (Fintype.card (Address (k + 1)) : ENNReal) * StationaryPrefixRecurrence.nodeBound rate p *
        ((rate : ENNReal) * (rate : ENNReal)⁻¹) := by ac_rfl
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (by exact_mod_cast ne_of_gt hr) ENNReal.coe_ne_top, mul_one]
        simp [nsmul_eq_mul]
  rw [hCancel]
  cases k with
  | zero => omega
  | succ k => exact StationaryLevelMeans.same_dimension_recurrence k hr hp hp' hLoad (n + 1) (by omega)

/-- Arrival-rate mixture of the actual source-driven LCFS-PR lifetimes. -/
def lcfsMeanDelay : ENNReal :=
  (∑ port : Bool, (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * ENNReal.ofReal
    (∫ gaps, LCFSArrivalMean.lifetime gaps
      ∂EquilibriumExponential.gapProcessLaw (RoutedPoissonSourceLaw.portRate rate p port))) / (rate : ENNReal)

include hr hp hp' hLoad in
theorem lcfsMeanDelay_eq : lcfsMeanDelay (rate := rate) (p := p) =
    StationaryPrefixRecurrence.nodeBound rate p / (rate : ENNReal) := by
  have hPositive (port : Bool) : 0 < RoutedPoissonSourceLaw.portRate rate p port := by
    apply NNReal.coe_pos.mp
    rw [RoutedPoissonSourceLaw.portRate, PoissonColourCounts.routing_rate]
    apply mul_pos (by exact_mod_cast hr)
    cases port
    · change 0 < 1 - (p : ℝ)
      exact sub_pos.mpr hp'
    · change 0 < (p : ℝ)
      exact hp
  have hEach (port : Bool) :
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * ENNReal.ofReal
        (∫ gaps, LCFSArrivalMean.lifetime gaps
          ∂EquilibriumExponential.gapProcessLaw (RoutedPoissonSourceLaw.portRate rate p port)) =
      ENNReal.ofReal ((RoutedPoissonSourceLaw.portRate rate p port : ℝ) /
        (1 - (RoutedPoissonSourceLaw.portRate rate p port : ℝ))) := by
    rw [LCFSArrivalMean.lifetime_mean (hPositive port) (LCFSRoutedSwitch.port_load rate p hLoad port)]
    have hRate : ENNReal.ofReal (RoutedPoissonSourceLaw.portRate rate p port : ℝ) =
        (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) := ENNReal.ofReal_coe_nnreal
    rw [← hRate, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 1
    ring
  unfold lcfsMeanDelay
  simp_rw [hEach]
  simp only [Fintype.sum_bool, StationaryPrefixRecurrence.nodeBound]
  rw [add_comm]

/-- The actual cumulative FIFO Palm delay obeys the first-level
conversion recurrence with the actual LCFS-PR arrival mean. -/
theorem expected_delay_recurrence_lcfs (n : ℕ) (hn : n + 1 < k + 1) :
    meanDelay k hr hp hp' hLoad (n + 1) hn ≤
      lcfsMeanDelay (rate := rate) (p := p) + meanDelay k hr hp hp' hLoad n (by omega) := by
  rw [lcfsMeanDelay_eq hr hp hp' hLoad]
  exact expected_delay_recurrence k hr hp hp' hLoad n hn

theorem stationary_prefix_eq_node_sum (m : ℕ) (hm : m ≤ k + 1) :
    StationaryPrefixRecurrence.mean k hr hp hp' hLoad m hm =
      ∑ level : Fin m, ∑ v : Address (k + 1),
        StationarySwitchMeans.nodeMean k hr hp hp' hLoad ⟨level.val, by omega⟩ v := by
  have hEach (level : Fin m) (v : Address (k + 1)) :
      Measurable (fun sample => StationarySwitchMeans.switch ⟨level.val, by omega⟩ v
        (PoissonFifoLimits.view ((NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.state 0 sample))) :=
    (StationarySwitchMeans.measurable_switch _ _).comp (PoissonFifoLimits.measurable_view.comp
      (JointStationaryNetwork.measurable_state _ 0))
  unfold StationaryPrefixRecurrence.mean StationaryPrefixRecurrence.occupation ClippedPopulation.population
  rw [lintegral_finsetSum _ (fun level _ => by
    exact Finset.measurable_sum _ (fun v _ => hEach level v))]
  apply Finset.sum_congr rfl
  intro level _
  exact lintegral_finsetSum _ (fun v _ => hEach level v)

theorem stationary_prefix_ne_top (m : ℕ) (hm : m ≤ k + 1) :
    StationaryPrefixRecurrence.mean k hr hp hp' hLoad m hm ≠ ⊤ := by
  rw [stationary_prefix_eq_node_sum]
  apply ENNReal.sum_ne_top.mpr
  intro level _
  apply ENNReal.sum_ne_top.mpr
  intro v _
  exact ne_top_of_le_ne_top (StationaryPrefixRecurrence.nodeBound_ne_top rate p)
    (StationarySwitchMeans.node_mean_le k hr hp hp' hLoad _ v)

theorem meanDelay_ne_top (n : ℕ) (hn : n < k + 1) :
    meanDelay k hr hp hp' hLoad n hn ≠ ⊤ := by
  have hFinite := stationary_prefix_ne_top k hr hp hp' hLoad (n + 1) (by omega)
  rw [← physical_little_law k hr hp hp' hLoad n hn] at hFinite
  intro hTop
  rw [hTop, ENNReal.mul_top (totalRate_ne_zero k hr)] at hFinite
  exact hFinite rfl

include hr hp hp' hLoad in
theorem lcfsMeanDelay_ne_top : lcfsMeanDelay (rate := rate) (p := p) ≠ ⊤ := by
  rw [lcfsMeanDelay_eq hr hp hp' hLoad]
  exact ENNReal.div_ne_top (StationaryPrefixRecurrence.nodeBound_ne_top rate p)
    (by exact_mod_cast ne_of_gt hr)

theorem expected_delay_difference (n : ℕ) (hn : n + 1 < k + 1) :
    (meanDelay k hr hp hp' hLoad (n + 1) hn).toReal -
      (meanDelay k hr hp hp' hLoad n (by omega)).toReal ≤
        (lcfsMeanDelay (rate := rate) (p := p)).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨lcfsMeanDelay_ne_top hr hp hp' hLoad,
      meanDelay_ne_top k hr hp hp' hLoad n (by omega)⟩)
    (expected_delay_recurrence_lcfs k hr hp hp' hLoad n hn)
  rw [ENNReal.toReal_add (lcfsMeanDelay_ne_top hr hp hp' hLoad)
    (meanDelay_ne_top k hr hp hp' hLoad n (by omega))] at h
  linarith

theorem first_meanDelay_le_lcfs : meanDelay k hr hp hp' hLoad 0 (by omega) ≤
    lcfsMeanDelay (rate := rate) (p := p) := by
  apply (ENNReal.mul_le_mul_iff_right (totalRate_ne_zero k hr) (totalRate_ne_top k)).mp
  rw [physical_little_law, lcfsMeanDelay_eq hr hp hp' hLoad, totalRate, div_eq_mul_inv]
  have hCancel : (Fintype.card (Address (k + 1)) : ENNReal) * (rate : ENNReal) *
      (StationaryPrefixRecurrence.nodeBound rate p * (rate : ENNReal)⁻¹) =
      (Fintype.card (Address (k + 1)) : ENNReal) * StationaryPrefixRecurrence.nodeBound rate p := by
    calc
      _ = (Fintype.card (Address (k + 1)) : ENNReal) * StationaryPrefixRecurrence.nodeBound rate p *
        ((rate : ENNReal) * (rate : ENNReal)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (by exact_mod_cast ne_of_gt hr) ENNReal.coe_ne_top, mul_one]
  rw [hCancel, stationary_prefix_eq_node_sum]
  change (∑ level : Fin 1, ∑ v : Address (k + 1),
    StationarySwitchMeans.nodeMean k hr hp hp' hLoad ⟨level.val, by omega⟩ v) ≤ _
  rw [Fin.sum_univ_one]
  calc
    _ ≤ ∑ _v : Address (k + 1), StationaryPrefixRecurrence.nodeBound rate p :=
      Finset.sum_le_sum (fun v _ => StationarySwitchMeans.node_mean_le k hr hp hp' hLoad _ v)
    _ = _ := by simp [nsmul_eq_mul]
end ButterflyQueues.JourneyPalmMean