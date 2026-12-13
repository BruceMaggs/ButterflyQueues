module
public import ButterflyQueues.SlottedStationarity
public import ButterflyQueues.BoundaryFirstMean
public import ButterflyQueues.SourceIntensity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace ButterflyQueues.SlottedBoundaryRecords
open Butterfly SlottedTime SlottedStationaryRecords StationaryPacketHistory

 theorem active_rate (rate : NNReal) (active : Bool) :
    RoutedPoissonSourceLaw.portRate rate (BoundaryInputs.routingParameter active) active = rate := by
  apply NNReal.eq
  rw [RoutedPoissonSourceLaw.portRate, PoissonColourCounts.routing_rate,
    BoundaryInputs.active_probability, mul_one]

 theorem first_source_preserving {rate : NNReal} (hr : 0 < rate) (active : Bool) :
    MeasurePreserving (fun cfg : StationaryFirstLevel.Snapshot => (cfg active).map Prod.fst)
      (StationaryFirstLevel.law rate (BoundaryInputs.routingParameter active))
      (EquilibriumExponential.sourceLaw rate) := by
  have h := RoutedPoissonSourceLaw.input_preserving hr (BoundaryInputs.routingParameter active) active
  rw [active_rate] at h
  refine ⟨(Measure.measurable_map _ measurable_fst).comp (measurable_pi_apply active), ?_⟩
  rw [← FirstLevelDepartureStreams.samplingLaw_map_state hr (BoundaryInputs.routingParameter active)]
  exact (Measure.map_map ((Measure.measurable_map _ measurable_fst).comp (measurable_pi_apply active))
    StationaryFirstLevel.measurable_state).trans h.map_eq

 theorem first_arrival_mean {d : ℕ} {rate : NNReal} (hr : 0 < rate) (active : Bool)
    (v : Address d) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ cfg, (cfg v active).map Prod.fst s ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) =
      (rate : ENNReal) * volume s := by
  have := StationaryFirstLevel.law_probability hr (BoundaryInputs.routingParameter active)
  have hP := (first_source_preserving hr active).comp
    (measurePreserving_eval_infinitePi (fun _ : Address d => StationaryFirstLevel.law rate (BoundaryInputs.routingParameter active)) v)
  exact (hP.lintegral_comp (Measure.measurable_coe hs)).trans (SourceIntensity.expected_count hr s hs)

 theorem first_events_stationary {d : ℕ} {rate : NNReal} (hr : 0 < rate) (active : Bool)
    (v : Address d) (h : ℝ) :
    IdentDistrib (fun cfg : StationaryFirstMerge.Configuration d => (cfg v active).map (MarkedCampbell.translate h))
      (fun cfg => cfg v active) (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active))
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
  let f := fun cfg : StationaryFirstMerge.Configuration d => cfg v active
  have hf : Measurable f := (measurable_pi_apply active).comp (measurable_pi_apply v)
  have hMove := StationaryFirstMerge.moveOrigin_preserving d hr (BoundaryInputs.routingParameter active) (-h)
  have hF : (fun cfg : StationaryFirstMerge.Configuration d => (cfg v active).map (MarkedCampbell.translate h)) =
      f ∘ StationaryFirstMerge.moveOrigin (-h) := by
    funext cfg
    simp only [f, Function.comp_apply, StationaryFirstMerge.moveOrigin, StationaryFirstLevel.moveOrigin, neg_neg]
  rw [hF]
  refine ⟨(hf.comp hMove.measurable).aemeasurable, hf.aemeasurable, ?_⟩
  rw [← Measure.map_map hf hMove.measurable, hMove.map_eq]

/-- The active first queue at a deterministic-routing endpoint has its
own concrete stationary Campbell process, including its proved input rate. -/
def firstProcess (d : ℕ) {rate : NNReal} (hr : 0 < rate) (active : Bool) (v : Address d) :
    MeasureCampbell.Process (StationaryFirstMerge.Configuration d)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) where
  events cfg := cfg v active
  measurable_events := (measurable_pi_apply active).comp (measurable_pi_apply v)
  stationary := first_events_stationary hr active v
  finite_time_intensity := by
    let P := StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)
    let events := fun cfg : StationaryFirstMerge.Configuration d => cfg v active
    have hm : Measurable events := (measurable_pi_apply active).comp (measurable_pi_apply v)
    have hStat : ∀ h, (P.bind events).map (MarkedCampbell.translate h) = P.bind events := by
      intro h
      rw [Measure.map_bind hm.aemeasurable (MarkedCampbell.measurable_translate h).aemeasurable]
      exact congrArg Measure.join (first_events_stationary hr active v h).map_eq
    apply StationaryMarkedTransport.finite_time_of_unit _ hStat
    rw [StationaryMarkedTransport.unitMarks_apply _ _ MeasurableSet.univ,
      Measure.bind_apply (measurableSet_Ioc.prod MeasurableSet.univ) hm.aemeasurable]
    have hRegion : (Prod.fst : LittleLaw.PacketMark → ℝ) ⁻¹' Set.Ioc (0 : ℝ) 1 =
        Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ := by ext packet; simp
    have hMean := first_arrival_mean hr active v (Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
    simp_rw [Measure.map_apply measurable_fst measurableSet_Ioc, hRegion] at hMean
    change (∫⁻ cfg, events cfg (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ∂P) ≠ ⊤
    rw [hMean]
    simp

 theorem first_rate {d : ℕ} {rate : NNReal} (hr : 0 < rate) (active : Bool) (v : Address d) :
    (firstProcess d hr active v).rate = (rate : ENNReal) := by
  rw [MeasureCampbell.Process.rate_eq_expected_unitCount]
  have hMean := first_arrival_mean hr active v (Set.Ioc (0 : ℝ) 1) measurableSet_Ioc
  have hRegion : (Prod.fst : LittleLaw.PacketMark → ℝ) ⁻¹' Set.Ioc (0 : ℝ) 1 =
      Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ := by ext packet; simp
  simp_rw [Measure.map_apply measurable_fst measurableSet_Ioc, hRegion] at hMean
  simpa [firstProcess] using hMean

 theorem first_accounting_pair {rate : NNReal} (hr : 0 < rate) (active : Bool)
    (pair : StationaryFirstLevel.Sample × ℝ) (hg : BoundarySource.Good rate active pair) (t : ℝ) :
    population (StationaryFirstLevel.state pair active) t =
      FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (StationaryFirstLevel.state pair active) t) := by
  let a := BoundarySource.stream hr pair hg
  let marks := FirstLevelDepartureStreams.marks pair.1
  have hStable : RoutedFifo.Stable a.time marks active := by
    intro i
    change Tendsto (Loynes.pastSum (RoutedFifo.increment
      (FirstLevelDepartureStreams.arrival pair.1 pair.2) (FirstLevelDepartureStreams.marks pair.1) active) i) atTop atBot
    rw [FirstLevelDepartureStreams.increment_eq]
    exact hg.2.1 i
  have hRec : BilateralSelection.Recurs marks active := by
    constructor <;> simpa only [marks, FirstLevelDepartureStreams.marks, hg.2.2, Set.ofPred_true] using Set.infinite_univ
  change (∫⁻ packet, LittleLaw.presentAt t packet ∂MarkedCampbell.countingMeasure (StationaryFirstLevel.packets active pair)) = _
  rw [RoutedFifoPacketAccounting.first_packets_eq,
    MarkedWorkload.firstLevel_workload_eq pair.1 pair.2 active hRec hg.2.1 t]
  exact RoutedFifoPacketAccounting.population_eq_workload a marks active hStable hRec t

 theorem first_accounting_single {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (t : ℝ) :
    ∀ᵐ cfg ∂StationaryFirstLevel.law rate (BoundaryInputs.routingParameter active),
      population (cfg active) t = FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg active) t) := by
  have hSet : MeasurableSet {cfg : StationaryFirstLevel.Snapshot | population (cfg active) t =
      FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg active) t)} :=
    measurableSet_eq_fun ((measurable_population t).comp (measurable_pi_apply active))
      (FifoPopulationAccounting.measurable_countOfWork.comp ((MarkedWorkload.measurable_workload t).comp (measurable_pi_apply active)))
  rw [← FirstLevelDepartureStreams.samplingLaw_map_state hr (BoundaryInputs.routingParameter active)]
  apply (ae_map_iff StationaryFirstLevel.measurable_state.aemeasurable hSet).mpr
  filter_upwards [BoundarySource.ae_good hr hRate active] with pair hg
  exact first_accounting_pair hr active pair hg t

 theorem first_mean_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (active : Bool) (v : Address (k + 1)) :
    (firstProcess (k + 1) hr active v).rate * (firstProcess (k + 1) hr active v).meanDelay ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) := by
  rw [← MeasureCampbell.Process.little_law]
  have := StationaryFirstLevel.law_probability hr (BoundaryInputs.routingParameter active)
  have hAccount := (measurePreserving_eval_infinitePi
    (fun _ : Address (k + 1) => StationaryFirstLevel.law rate (BoundaryInputs.routingParameter active)) v).quasiMeasurePreserving.ae
      (first_accounting_single hr hRate active 0)
  calc
    _ = ∫⁻ cfg, BoundaryFirstMean.count active v cfg ∂StationaryFirstMerge.law (k + 1) rate (BoundaryInputs.routingParameter active) :=
      lintegral_congr_ae hAccount
    _ ≤ _ := BoundaryFirstMean.mean_bound k hr hRate active v

 theorem cascade_single_integral (offset : ℝ) (duration : NNReal) :
    (∫⁻ a : ℝ, SlottedMarkedPopulation.batchPresence (BoundarySnapshot.cascade offset (a, duration))) = 1 := by
  classical
  have hKernel : (fun a : ℝ => SlottedMarkedPopulation.batchPresence (BoundarySnapshot.cascade offset (a, duration))) =
      (Set.Ico (-(duration : ℝ) - offset - 1) (-(duration : ℝ) - offset)).indicator (fun _ => (1 : ENNReal)) := by
    funext a
    simp only [SlottedMarkedPopulation.batchPresence, BoundarySnapshot.cascade, MarkedCampbell.departureEpoch,
      NNReal.coe_one, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ico]
    have h : (-(1 : ℝ) ≤ a + (duration : ℝ) + offset ∧ a + (duration : ℝ) + offset < 0) ↔
        (-(duration : ℝ) - offset - 1 ≤ a ∧ a < -(duration : ℝ) - offset) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [h]
  rw [hKernel, lintegral_indicator measurableSet_Ico]
  simp only [setLIntegral_const, one_mul, Real.volume_Ico]
  convert ENNReal.ofReal_one using 1 <;> congr 1 <;> ring

 theorem cascade_mean {d : ℕ} {rate : NNReal} (hr : 0 < rate) (active : Bool) (v : Address d)
    (c : Clock) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (offset : ℝ) :
    (∫⁻ cfg, population (rounded c false ((cfg v active).map (BoundarySnapshot.cascade offset))) phase
      ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) = (rate : ENNReal) := by
  let proc := firstProcess d hr active v
  let obs := SlottedMarkedPopulation.batchPresence ∘ BoundarySnapshot.cascade offset
  have hm : Measurable obs := SlottedMarkedPopulation.measurable_batchPresence.comp (BoundarySnapshot.measurable_cascade offset)
  let : IsProbabilityMeasure proc.palmDuration := proc.palmDuration_probability
  calc
    _ = ∫⁻ cfg, ∫⁻ packet, obs packet ∂proc.events cfg ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active) := by
      apply lintegral_congr
      intro cfg
      rw [population_rounded c false _ hPhase hPhase']
      simp only [Bool.false_eq_true, ite_false]
      exact lintegral_map SlottedMarkedPopulation.measurable_batchPresence (BoundarySnapshot.measurable_cascade offset)
    _ = proc.rate * ∫⁻ a : ℝ, ∫⁻ duration : NNReal, obs (a, duration) ∂proc.palmDuration := proc.campbell obs hm
    _ = proc.rate * ∫⁻ duration : NNReal, (∫⁻ a : ℝ, obs (a, duration)) ∂proc.palmDuration := by
      congr 1
      exact lintegral_lintegral_swap hm.aemeasurable
    _ = proc.rate := by
      simp only [obs, Function.comp_apply, cascade_single_integral, lintegral_const, measure_univ, one_mul, mul_one]
    _ = _ := first_rate hr active v

 def records {d : ℕ} (c : Clock) (active : Bool) (cfg : StationaryFirstMerge.Configuration d)
    (level : ℕ) (v : Address d) (port : Bool) : Measure LittleLaw.PacketMark :=
  rounded c (decide (level = 0)) (BoundarySnapshot.events active cfg level v port)

 theorem inactive_empty {d : ℕ} (c : Clock) (active : Bool) (cfg : StationaryFirstMerge.Configuration d)
    (level : ℕ) (v : Address d) : records c active cfg level v (!active) = 0 := by
  simp [records, BoundarySnapshot.events, rounded]

 def nodePopulation {d : ℕ} (c : Clock) (active : Bool) (phase : ℝ) (level : ℕ) (v : Address d)
    (cfg : StationaryFirstMerge.Configuration d) : ENNReal :=
  population (records c active cfg level v active) phase + population (records c active cfg level v (!active)) phase

 theorem nodePopulation_eq_active {d : ℕ} (c : Clock) (active : Bool) (phase : ℝ)
    (level : ℕ) (v : Address d) (cfg : StationaryFirstMerge.Configuration d) :
    nodePopulation c active phase level v cfg = population (records c active cfg level v active) phase := by
  rw [nodePopulation, inactive_empty]
  simp [StationaryPacketHistory.population]

 def expected (d : ℕ) (rate : NNReal) (c : Clock) (active : Bool) (phase : ℝ) (level : ℕ) (v : Address d) : ENNReal :=
  ∫⁻ cfg, nodePopulation c active phase level v cfg ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)

 theorem first_expected (d : ℕ) {rate : NNReal} (hr : 0 < rate) (c : Clock) (active : Bool)
    {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (v : Address d) :
    expected d rate c active phase 0 v =
      (firstProcess d hr active v).rate * (firstProcess d hr active v).meanDelay +
        (rate : ENNReal) * ENNReal.ofReal phase := by
  unfold expected
  simp_rw [nodePopulation_eq_active]
  simp only [records, BoundarySnapshot.events, ite_eq_left rfl]
  change (∫⁻ cfg, population (rounded c true ((firstProcess d hr active v).events cfg)) phase
    ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) = _
  rw [mean_rounded c true (firstProcess d hr active v) hPhase hPhase']
  simp only [Bool.true_eq, ite_true]
  rw [first_rate]

 theorem downstream_expected (d : ℕ) {rate : NNReal} (hr : 0 < rate) (c : Clock) (active : Bool)
    {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width) (n : ℕ) (v : Address d) :
    expected d rate c active phase (n + 1) v = (rate : ENNReal) := by
  unfold expected
  simp_rw [nodePopulation_eq_active]
  simpa only [records, BoundarySnapshot.events, ite_true, Nat.succ_ne_zero, decide_false, ite_false] using
    cascade_mean hr active (BoundarySnapshot.origin active (n + 1) v) c hPhase hPhase' (((n + 1 : ℕ) : ℝ) - 1)

 theorem queue_size_bound (k : ℕ) {rate : NNReal} (hr : 0 < rate) (hRate : (rate : ℝ) < 1)
    (c : Clock) (active : Bool) {phase : ℝ} (hPhase : 0 ≤ phase) (hPhase' : phase < c.width)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    expected (k + 1) rate c active phase j.val v ≤
      ENNReal.ofReal ((rate : ℝ) / (1 - (rate : ℝ))) +
        (rate : ENNReal) * ENNReal.ofReal c.width := by
  cases hj : j.val with
  | zero =>
    rw [first_expected _ hr c active hPhase hPhase']
    apply add_le_add (first_mean_bound k hr hRate active v)
    exact mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hPhase'.le) (by exact zero_le) (by exact zero_le)
  | succ n =>
    rw [downstream_expected _ hr c active hPhase hPhase']
    apply le_trans _ (le_add_of_nonneg_right (by exact zero_le))
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sub_pos.mpr hRate)).mpr
    nlinarith [sq_nonneg (rate : ℝ)]

end ButterflyQueues.SlottedBoundaryRecords




