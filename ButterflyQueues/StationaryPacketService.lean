module
public import ButterflyQueues.StationaryPacketHistory
public import ButterflyQueues.StationaryMarkedTransport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.StationaryPacketService
open Butterfly StationaryPacketHistory

def UnitService (events : Measure LittleLaw.PacketMark) : Prop :=
  ∀ᵐ packet ∂events, (1 : NNReal) ≤ packet.2

theorem measurableSet_unitService : MeasurableSet {events | UnitService events} := by
  have hSet : {events | UnitService events} =
      {events : Measure LittleLaw.PacketMark | events {packet | ¬ (1 : NNReal) ≤ packet.2} = 0} := by
    ext events
    exact ae_iff
  rw [hSet]
  exact measurableSet_eq_fun (Measure.measurable_coe
    ((measurableSet_le measurable_const measurable_snd).compl)) measurable_const

theorem routed_unit_service (a : ℤ → ℝ) (marks : ℤ → Bool) (port : Bool)
    (hNonneg : ∀ i, 0 ≤ RoutedFifo.waiting a marks port i) :
    UnitService (MarkedCampbell.countingMeasure (RoutedFifoPacketAccounting.packets a marks port)) := by
  apply Measure.ae_sum_iff.mpr
  intro i
  by_cases hMark : marks i = port
  · simp only [RoutedFifoPacketAccounting.packets, ite_eq_left hMark, MarkedCampbell.eventMeasure, Sum.elim_inr]
    apply (ae_dirac_iff (measurableSet_le measurable_const measurable_snd)).mpr
    change (1 : NNReal) ≤ (RoutedFifo.waiting a marks port i + 1).toNNReal
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hNonneg i])]
    norm_num only [NNReal.coe_one]
    linarith [hNonneg i]
  · simp [RoutedFifoPacketAccounting.packets, hMark, MarkedCampbell.eventMeasure]

theorem first_state_unit_service {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    ∀ᵐ cfg ∂StationaryFirstLevel.law rate p, ∀ port, UnitService (cfg port) := by
  rw [ae_all_iff]
  intro port
  rw [← FirstLevelDepartureStreams.samplingLaw_map_state hr p]
  apply (ae_map_iff StationaryFirstLevel.measurable_state.aemeasurable
    (measurableSet_unitService.preimage (measurable_pi_apply port))).mpr
  filter_upwards [FirstLevelSourceRegularity.ae_regular hr p hp hp' hLoad] with pair hPair
  change UnitService (MarkedCampbell.countingMeasure (StationaryFirstLevel.packets port pair))
  rw [RoutedFifoPacketAccounting.first_packets_eq]
  apply routed_unit_service
  intro i
  have hStable : RoutedFifo.Stable (FirstLevelDepartureStreams.arrival pair.1 pair.2)
      (FirstLevelDepartureStreams.marks pair.1) port := by
    intro j
    rw [FirstLevelDepartureStreams.increment_eq]
    exact (hPair.2.2.2 port).1 j
  exact RoutedFifo.waiting_nonneg _ _ _ hStable i

variable {d : ℕ} {rate : NNReal} {p : unitInterval}

theorem native_unit_service (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (n : ℕ) (hn : n < d) :
    ∀ᵐ sample ∂(NativeFifoHistory.model (d := d) hr hp hp' hLoad n hn).reference.base.measure,
      ∀ level, level < n + 1 → ∀ q,
        UnitService ((native hr hp hp' hLoad n hn).events sample level q) := by
  induction n with
  | zero =>
      have hCfg : ∀ᵐ cfg ∂StationaryFirstMerge.law d rate p, ∀ address port, UnitService (cfg address port) := by
        rw [ae_all_iff]
        intro address
        have := StationaryFirstLevel.law_probability hr p
        exact (measurePreserving_eval_infinitePi
          (fun _ : Address d => StationaryFirstLevel.law rate p) address).quasiMeasurePreserving.ae
          (first_state_unit_service hr hp hp' hLoad)
      have hRetained := (RetainedInitialLayer.configuration_preserving d hr p hp hp' hLoad).quasiMeasurePreserving.ae hCfg
      filter_upwards [hRetained] with sample hSample
      intro level hLevel q
      have hZero : level = 0 := by omega
      change UnitService (if level = 0 then sample.val.1 q.1 q.2 else 0)
      rw [ite_eq_left hZero]
      exact hSample q.1 q.2
  | succ n ih =>
      let old := (NativeFifoHistory.model (d := d) hr hp hp' hLoad n (by omega)).reference
      let stage : Fin d := ⟨n, by omega⟩
      have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae (ih (by omega))
      filter_upwards [hOld] with sample hSample
      intro level hLevel q
      change UnitService (if level = old.length then
        StationaryButterflyStep.snapshot old.base.input stage sample.val q.1 q.2 else
        (native hr hp hp' hLoad n (by omega)).events
          (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) level q)
      by_cases h : level = old.length
      · rw [ite_eq_left h]
        change UnitService (MarkedCampbell.countingMeasure
          (StationaryButterflyStep.packets old.base.input stage q.2 sample.val q.1))
        rw [RoutedFifoPacketAccounting.downstream_packets_eq]
        apply routed_unit_service
        intro i
        exact Loynes.backwardWorkload_nonneg _ i ((sample.property q.1 q.2).2 i)
      · rw [ite_eq_right h]
        exact hSample level (by
          have hLength : old.length = n + 1 := NativeFifoHistory.reference_length hr hp hp' hLoad n (by omega)
          omega) q

/-- Every arrival in a unit window remains present at its right endpoint,
since each actual service duration is at least one. -/
theorem arrival_window_le (events : Measure LittleLaw.PacketMark) (hService : UnitService events) (t : ℝ) :
    events (Set.Ioc t (t + 1) ×ˢ Set.univ) ≤ population events (t + 1) := by
  classical
  rw [← lintegral_indicator_one (measurableSet_Ioc.prod MeasurableSet.univ)]
  apply lintegral_mono_ae
  filter_upwards [hService] with packet hPacket
  by_cases hIn : packet ∈ Set.Ioc t (t + 1) ×ˢ Set.univ
  · rw [Set.indicator_of_mem hIn]
    change (1 : ENNReal) ≤ LittleLaw.presentAt (t + 1) packet
    have hDuration : (1 : ℝ) ≤ packet.2 := by exact_mod_cast hPacket
    have hPresent : t + 1 ∈ Set.Ico packet.1 (packet.1 + (packet.2 : ℝ)) :=
      ⟨hIn.1.2, by linarith [hIn.1.1]⟩
    rw [LittleLaw.presentAt, Set.indicator_of_mem hPresent]
  · rw [Set.indicator_of_notMem hIn]
    exact zero_le
theorem presence_translate (h t : ℝ) (packet : LittleLaw.PacketMark) :
    LittleLaw.presentAt (t + h) (MarkedCampbell.translate h packet) = LittleLaw.presentAt t packet := by
  classical
  rw [LittleLaw.presentAt, LittleLaw.presentAt, Set.indicator_apply, Set.indicator_apply]
  have hCond : (t + h ∈ Set.Ico (MarkedCampbell.translate h packet).1
      ((MarkedCampbell.translate h packet).1 + ((MarkedCampbell.translate h packet).2 : ℝ))) ↔
      t ∈ Set.Ico packet.1 (packet.1 + (packet.2 : ℝ)) := by
    change (h + packet.1 ≤ t + h ∧ t + h < h + packet.1 + (packet.2 : ℝ)) ↔
      (packet.1 ≤ t ∧ t < packet.1 + (packet.2 : ℝ))
    constructor <;> rintro ⟨ha, hd⟩ <;> constructor <;> linarith
  simp only [hCond]

theorem population_translate (events : Measure LittleLaw.PacketMark) (h t : ℝ) :
    population (events.map (MarkedCampbell.translate h)) (t + h) = population events t := by
  rw [population, lintegral_map (measurable_presence (t + h)) (MarkedCampbell.measurable_translate h)]
  exact lintegral_congr (presence_translate h t)

theorem mean_population_stationary (system : JointStationaryNetwork.StatefulLayer d rate p)
    (records : Marking system) (level : ℕ) (q : Address d × Bool) (t : ℝ) :
    (∫⁻ sample, population (records.events sample level q) t ∂system.base.measure) =
      ∫⁻ sample, population (records.events sample level q) 0 ∂system.base.measure := by
  have hFunction (sample : system.base.Sample) : population (records.events sample level q) t =
      population (records.events (system.base.input.timeShift (-t) sample) level q) 0 := by
    rw [records.covariance]
    simpa only [add_neg_cancel] using (population_translate (records.events sample level q) (-t) t).symm
  calc
    _ = ∫⁻ sample, population (records.events (system.base.input.timeShift (-t) sample) level q) 0
        ∂system.base.measure := lintegral_congr hFunction
    _ = _ := (system.base.input.preserving (-t)).lintegral_comp
      ((measurable_population 0).comp (records.measurable_events level q))

/-- The actual marked queue intensity has finite expected counts on every
compact time interval. It follows from unit service and the concrete mean
population bound, with no finite-intensity assumption. -/
theorem native_finite_time (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (v : Address (k + 1)) (port : Bool) :
    IsFiniteMeasureOnCompacts (((native (d := k + 1) hr hp hp' hLoad k (by omega)).intensity
      (NativeFifoHistory.model hr hp hp' hLoad k (by omega)).reference j.val (v, port)).map Prod.fst) := by
  let system := (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference
  let records := native (d := k + 1) hr hp hp' hLoad k (by omega)
  let M := records.intensity system j.val (v, port)
  have hStationary (h : ℝ) : M.map (StationaryMarkedTransport.translate h) = M :=
    records.intensity_stationary system j.val (v, port) h
  apply StationaryMarkedTransport.finite_time_of_unit M hStationary
  have hUnit : StationaryMarkedTransport.unitMarks M Set.univ =
      ∫⁻ sample, records.events sample j.val (v, port) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ∂system.base.measure := by
    rw [StationaryMarkedTransport.unitMarks_apply M Set.univ MeasurableSet.univ]
    exact Measure.bind_apply (measurableSet_Ioc.prod MeasurableSet.univ)
      (records.measurable_events j.val (v, port)).aemeasurable
  rw [hUnit]
  have hLe : (∫⁻ sample, records.events sample j.val (v, port) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ) ∂system.base.measure) ≤
      ∫⁻ sample, population (records.events sample j.val (v, port)) 1 ∂system.base.measure := by
    apply lintegral_mono_ae
    filter_upwards [native_unit_service (d := k + 1) hr hp hp' hLoad k (by omega)] with sample hSample
    simpa only [zero_add] using arrival_window_le _ (hSample j.val j.isLt (v, port)) 0
  have hZero := mean_population_stationary system records j.val (v, port) 1
  rw [hZero] at hLe
  have hSwitch : (∫⁻ sample, population (records.events sample j.val (v, port)) 0 ∂system.base.measure) ≤
      ∫⁻ sample, population (records.events sample j.val (v, false)) 0 +
        population (records.events sample j.val (v, true)) 0 ∂system.base.measure := by
    apply lintegral_mono
    intro sample
    cases port
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((hLe.trans hSwitch).trans (native_switch_mean_bound k hr hp hp' hLoad j v))
end ButterflyQueues.StationaryPacketService