module
public import ButterflyQueues.RoutedFifoPacketAccounting
public import ButterflyQueues.JointStationaryNetwork
public import ButterflyQueues.NativeFifoHistory
public import ButterflyQueues.StationarySwitchMeans
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
namespace ButterflyQueues.StationaryPacketHistory
open Butterfly JointStationaryNetwork

def population (events : Measure LittleLaw.PacketMark) (t : ℝ) : ENNReal :=
  ∫⁻ packet, LittleLaw.presentAt t packet ∂events

theorem measurable_presence (t : ℝ) : Measurable (LittleLaw.presentAt t) := by
  classical
  have hEq : LittleLaw.presentAt t = (fun packet : LittleLaw.PacketMark =>
      if packet.1 ≤ t ∧ t < packet.1 + (packet.2 : ℝ) then (1 : ENNReal) else 0) := by
    funext packet
    rw [LittleLaw.presentAt, Set.indicator_apply]
    rfl
  rw [hEq]
  exact Measurable.ite
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add
        (measurable_coe_nnreal_real.comp measurable_snd)))) measurable_const measurable_const

theorem measurable_population (t : ℝ) : Measurable (fun events => population events t) :=
  Measure.measurable_lintegral (measurable_presence t)

theorem first_state_accounting {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) (t : ℝ) :
    ∀ᵐ cfg ∂StationaryFirstLevel.law rate p, ∀ port,
      population (cfg port) t = FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg port) t) := by
  rw [ae_all_iff]
  intro port
  have hSet : MeasurableSet {cfg : StationaryFirstLevel.Snapshot |
      population (cfg port) t = FifoPopulationAccounting.countOfWork (MarkedWorkload.workload (cfg port) t)} :=
    measurableSet_eq_fun ((measurable_population t).comp (measurable_pi_apply port))
      (FifoPopulationAccounting.measurable_countOfWork.comp
        ((MarkedWorkload.measurable_workload t).comp (measurable_pi_apply port)))
  rw [← FirstLevelDepartureStreams.samplingLaw_map_state hr p]
  apply (ae_map_iff StationaryFirstLevel.measurable_state.aemeasurable hSet).mpr
  filter_upwards [FirstLevelSourceRegularity.ae_regular hr p hp hp' hLoad] with pair hPair
  exact RoutedFifoPacketAccounting.first_population_eq hr pair hPair port t

/-- Actual packet records attached to an existing stationary workload
construction, with proved physical count accounting and a common time shift. -/
structure Marking {d : ℕ} {rate : NNReal} {p : unitInterval} (system : StatefulLayer d rate p) where
  events : system.base.Sample → ℕ → (Address d × Bool) → Measure LittleLaw.PacketMark
  measurable_events : ∀ level q, Measurable (fun sample => events sample level q)
  covariance : ∀ h sample level q,
    events (system.base.input.timeShift h sample) level q =
      (events sample level q).map (MarkedCampbell.translate h)
  accounting : ∀ t, ∀ᵐ sample ∂system.base.measure, ∀ level, level < system.length → ∀ q,
    population (events sample level q) t = FifoPopulationAccounting.countOfWork (system.state t sample level q)

variable {d : ℕ} {rate : NNReal} {p : unitInterval}

/-- First-level records are the actual retained stationary packet
measures. Their population identity is transported from the original source. -/
def first (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    Marking (JointStationaryNetwork.first d hr hp hp' hLoad) where
  events sample level q := if level = 0 then sample.val.1 q.1 q.2 else 0
  measurable_events level q := by
    by_cases h : level = 0
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp (measurable_fst.comp measurable_subtypeVal))
    · simp only [ite_eq_right h]; exact measurable_const
  covariance h sample level q := by
    by_cases hLevel : level = 0
    · simp only [ite_eq_left hLevel]
      change (sample.val.1 q.1 q.2).map (MarkedCampbell.translate (- -h)) = _
      simp only [neg_neg]
    · simp only [ite_eq_right hLevel, Measure.map_zero]
  accounting t := by
    have hCfg : ∀ᵐ cfg ∂StationaryFirstMerge.law d rate p, ∀ address port,
        population (cfg address port) t = FifoPopulationAccounting.countOfWork
          (MarkedWorkload.workload (cfg address port) t) := by
      rw [ae_all_iff]
      intro address
      have := StationaryFirstLevel.law_probability hr p
      exact (measurePreserving_eval_infinitePi
        (fun _ : Address d => StationaryFirstLevel.law rate p) address).quasiMeasurePreserving.ae
        (first_state_accounting hr hp hp' hLoad t)
    have hRetained := (RetainedInitialLayer.configuration_preserving d hr p hp hp' hLoad).quasiMeasurePreserving.ae hCfg
    filter_upwards [hRetained] with sample hSample
    intro level hLevel q
    have hZero : level = 0 := by change level < 1 at hLevel; omega
    simp only [ite_eq_left hZero]
    change population (sample.val.1 q.1 q.2) t = FifoPopulationAccounting.countOfWork
      (if level = 0 then MarkedWorkload.workload (sample.val.1 q.1 q.2) t else 0)
    rw [ite_eq_left hZero]
    exact hSample q.1 q.2

/-- Adding a physical FIFO layer retains all upstream packet measures
and attaches the actual newly routed FIFO lifetimes. -/
def next (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (old : StatefulLayer d rate p) (records : Marking old) (stage : Fin d) :
    Marking (JointStationaryNetwork.next hr hp hp' hLoad old stage) where
  events sample level q := if level = old.length then
    StationaryButterflyStep.snapshot old.base.input stage sample.val q.1 q.2
    else records.events (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) level q
  measurable_events level q := by
    by_cases h : level = old.length
    · simp only [ite_eq_left h]
      exact (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp
        ((StationaryButterflyStep.measurable_snapshot old.base.input stage).comp measurable_subtypeVal))
    · simp only [ite_eq_right h]
      exact (records.measurable_events level q).comp
        (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).measurable
  covariance h sample level q := by
    by_cases hLevel : level = old.length
    · simp only [ite_eq_left hLevel]
      exact congrFun (congrFun (StationaryButterflyStep.snapshot_covariance old.base.input stage sample.val h) q.1) q.2
    · simp only [ite_eq_right hLevel]
      change records.events (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage
        ((StationaryLayerClosure.next hr hp hp' hLoad old.base stage).input.timeShift h sample)) level q = _
      rw [StationaryLayerClosure.nextProjection_timeShift]
      exact records.covariance h _ level q
  accounting t := by
    have hOld := (StationaryLayerClosure.nextProjection_preserving hr hp hp' hLoad old.base stage).quasiMeasurePreserving.ae (records.accounting t)
    have hNew := RoutedFifoPacketAccounting.ae_next_population_eq hr hp hp' hLoad old.base stage
    filter_upwards [hOld, hNew] with sample hOldSample hNewSample
    intro level hLevel q
    by_cases h : level = old.length
    · simp only [ite_eq_left h]
      change population _ t = FifoPopulationAccounting.countOfWork
        (if level = old.length then StationaryButterflyStep.queueWorkload old.base.input stage sample t q
          else old.state t (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) level q)
      rw [ite_eq_left h]
      exact hNewSample q.1 q.2 t
    · simp only [ite_eq_right h]
      change population _ t = FifoPopulationAccounting.countOfWork
        (if level = old.length then StationaryButterflyStep.queueWorkload old.base.input stage sample t q
          else old.state t (StationaryLayerClosure.nextProjection hr hp hp' hLoad old.base stage sample) level q)
      rw [ite_eq_right h]
      exact hOldSample level (by change level < old.length + 1 at hLevel; omega) q

/-- Packet measures for the same native stationary FIFO model used in
the final queue-size theorem, rather than an independently postulated law. -/
def native (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1) :
    (n : ℕ) → (hn : n < d) → Marking (NativeFifoHistory.model hr hp hp' hLoad n hn).reference
  | 0, _ => first hr hp hp' hLoad
  | n + 1, hn => next hr hp hp' hLoad _ (native hr hp hp' hLoad n (by omega)) ⟨n, by omega⟩
namespace Marking
variable (system : StatefulLayer d rate p) (records : Marking system)

def intensity (level : ℕ) (q : Address d × Bool) : Measure LittleLaw.PacketMark :=
  system.base.measure.bind (fun sample => records.events sample level q)

theorem events_stationary (level : ℕ) (q : Address d × Bool) (h : ℝ) :
    IdentDistrib (fun sample => (records.events sample level q).map (MarkedCampbell.translate h))
      (fun sample => records.events sample level q) system.base.measure system.base.measure := by
  have hm := records.measurable_events level q
  have hShift := system.base.input.preserving h
  refine ⟨((Measure.measurable_map _ (MarkedCampbell.measurable_translate h)).comp hm).aemeasurable,
    hm.aemeasurable, ?_⟩
  have hFunction : (fun sample => (records.events sample level q).map (MarkedCampbell.translate h)) =
      (fun sample => records.events sample level q) ∘ system.base.input.timeShift h := by
    funext sample
    exact (records.covariance h sample level q).symm
  rw [hFunction, ← Measure.map_map hm hShift.measurable, hShift.map_eq]

theorem intensity_stationary (level : ℕ) (q : Address d × Bool) (h : ℝ) :
    (records.intensity system level q).map (MarkedCampbell.translate h) = records.intensity system level q := by
  rw [intensity, Measure.map_bind (records.measurable_events level q).aemeasurable
    (MarkedCampbell.measurable_translate h).aemeasurable]
  exact congrArg Measure.join (records.events_stationary system level q h).map_eq
end Marking

/-- The expected physical packet count in the constructed marked process
has the already proved per-switch FIFO bound, with no accounting premise. -/
theorem native_switch_mean_bound (k : ℕ) (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (v : Address (k + 1)) :
    (∫⁻ sample,
      population ((native (d := k + 1) hr hp hp' hLoad k (by omega)).events sample j.val (v, false)) 0 +
      population ((native (d := k + 1) hr hp hp' hLoad k (by omega)).events sample j.val (v, true)) 0
      ∂(NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.base.measure) ≤
      ENNReal.ofReal (((rate : ℝ) * (p : ℝ)) / (1 - (rate : ℝ) * (p : ℝ)) +
        ((rate : ℝ) * (1 - (p : ℝ))) / (1 - (rate : ℝ) * (1 - (p : ℝ)))) := by
  have hAccounting := (native (d := k + 1) hr hp hp' hLoad k (by omega)).accounting 0
  have hj : j.val < (NativeFifoHistory.model (d := k + 1) hr hp hp' hLoad k (by omega)).reference.length := by
    rw [NativeFifoHistory.reference_length]
    exact j.isLt
  calc
    _ = StationarySwitchMeans.nodeMean k hr hp hp' hLoad j v := by
      apply lintegral_congr_ae
      filter_upwards [hAccounting] with sample hSample
      exact congrArg₂ (· + ·) (hSample j.val hj (v, false)) (hSample j.val hj (v, true))
    _ ≤ _ := StationarySwitchMeans.queue_size_bound_interior k hr hp hp' hLoad j v
end ButterflyQueues.StationaryPacketHistory