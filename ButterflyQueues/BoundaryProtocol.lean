module
public import ButterflyQueues.BoundarySource
public import ButterflyQueues.BoundarySnapshot
public import ButterflyQueues.FiniteTraffic

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace ButterflyQueues.BoundaryProtocol
open Butterfly TailCoupling RoutedQueueRestriction BoundaryQueueCoupling BoundarySnapshot
open BilateralButterflyConstruction

abbrev Configuration := FiniteTraffic.Configuration
abbrev Noise (d : ℕ) := Configuration d × Sources d

noncomputable def inputs {d : ℕ} (active : Bool) (data : Noise d) : ℕ → Address d → ℕ → ℝ
  | 0, v => BoundarySource.external (data.2 v)
  | level + 1, v => FiniteArrivalPrefix.initialArrivals
      (FiniteTraffic.initialAt data.1 level (upstream (!active) level v) (!active))
      (output (FiniteTraffic.initialAt data.1 level (upstream active level v) active)
        (inputs active data level (upstream active level v)))

noncomputable def snapshot {d : ℕ} (active : Bool) (t : ℝ) (data : Noise d) : Arc d → ℝ :=
  fun arc => if arc.2.2 = active then
    (queueWorkload (inputs active data arc.1 arc.2.1) (data.1 arc.1 arc.2.1 active).clearance t).toReal
    else (ENNReal.ofReal ((data.1 arc.1 arc.2.1 arc.2.2).clearance - t)).toReal

theorem measurable_inputs {d : ℕ} (active : Bool) (level : ℕ) (v : Address d) (n : ℕ) :
    Measurable (fun data : Noise d => inputs active data level v n) := by
  induction level generalizing v n with
  | zero => exact (BoundarySource.measurable_external n).comp ((measurable_pi_apply v).comp measurable_snd)
  | succ level ih =>
      exact FiniteArrivalPrefix.measurable_initialArrivals _
        ((FiniteTraffic.measurable_initialAt level _ _).comp measurable_fst) _
        (fun k => measurable_random_output _
          ((FiniteTraffic.measurable_initialAt level _ _).comp measurable_fst) _
          (fun j => ih _ j) k) n

theorem measurable_snapshot {d : ℕ} (active : Bool) (t : ℝ) :
    Measurable (@snapshot d active t) := by
  apply measurable_pi_iff.mpr
  intro arc
  have hInit (port : Bool) : Measurable (fun data : Noise d => data.1 arc.1 arc.2.1 port) :=
    (measurable_pi_apply port).comp ((measurable_pi_apply arc.2.1).comp
      ((measurable_pi_apply arc.1).comp measurable_fst))
  unfold snapshot
  split_ifs
  · exact (measurable_queueWorkload _ _ t (fun n => measurable_inputs active arc.1 arc.2.1 n)
      (InitialQueue.measurable_clearance.comp (hInit active))).ennreal_toReal
  · exact (((InitialQueue.measurable_clearance.comp (hInit arc.2.2)).sub_const t).ennreal_ofReal).ennreal_toReal

theorem queue_separated (q : Queue) : TwoSidedMerge.Separated q.departure.time := by
  intro i
  rw [q.recursion]
  linarith [le_max_right (q.arrival.time (i + 1)) (q.departure.time i)]

def queues {d : ℕ} (active : Bool) (roots : Address d → Queue) : ℕ → Address d → Queue
  | 0, v => roots v
  | n + 1, v => afterSeparated (queues active roots n (upstream active n v)).departure
      (queue_separated _)

theorem departure_time {d : ℕ} (active : Bool) (roots : Address d → Queue)
    (level : ℕ) (v : Address d) (i : ℤ) :
    (queues active roots level v).departure.time i =
      (roots (origin active level v)).departure.time i + (level : ℝ) := by
  induction level generalizing v with
  | zero => simp only [queues, origin, Nat.cast_zero, add_zero]
  | succ level ih =>
      change (queues active roots level (upstream active level v)).departure.time i + 1 = _
      rw [ih]
      simp only [origin, Nat.cast_add, Nat.cast_one]
      ring

theorem reference_workload {d : ℕ} (active : Bool) (roots : Address d → Queue)
    (cfg : StationaryFirstMerge.Configuration d)
    (hWork : ∀ v t, bilateralWorkload (roots v).arrival.time (roots v).departure.time t =
      MarkedWorkload.workload (cfg v active) t)
    (hCounts : ∀ v, TwoSidedMerge.countingMeasure (roots v).departure =
      (cfg v active).map MarkedCampbell.departureEpoch)
    (level : ℕ) (v : Address d) (t : ℝ) :
    bilateralWorkload (queues active roots level v).arrival.time
      (queues active roots level v).departure.time t =
      MarkedWorkload.workload (events active cfg level v active) t := by
  cases level with
  | zero => simpa only [queues, events, ↓reduceIte] using hWork v t
  | succ level =>
      have hMap : events active cfg (level + 1) v active =
          (CanonicalDeparture.points (roots (origin active (level + 1) v)).departure.time).map
            (fun s : ℝ => (s + (level : ℝ), (1 : ℝ≥0))) := by
        simp only [events, ↓reduceIte, Nat.add_one_ne_zero]
        have hCount := hCounts (origin active (level + 1) v)
        change CanonicalDeparture.points _ = _ at hCount
        have hm : Measurable (fun s : ℝ => (s + (level : ℝ), (1 : ℝ≥0))) :=
          (measurable_id.add_const _).prodMk measurable_const
        rw [hCount, Measure.map_map hm MarkedCampbell.measurable_departureEpoch]
        congr 1
        funext event
        simp only [cascade, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [hMap, BoundarySnapshot.unit_workload]
      unfold bilateralWorkload
      apply iSup_congr
      intro i
      have hA : (queues active roots (level + 1) v).arrival.time i =
          (roots (origin active (level + 1) v)).departure.time i + (level : ℝ) :=
        departure_time active roots level (upstream active level v) i
      rw [hA, departure_time]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc]

theorem compare_levels {d : ℕ} (active : Bool) (data : Noise d) (roots : Address d → Queue)
    (mean : ℝ) (hLoad : 1 < mean)
    (hExternal : ∀ v, positive (roots v).arrival = BoundarySource.external (data.2 v))
    (hMean : ∀ v, Tendsto (fun n => BoundarySource.external (data.2 v) n / (n : ℝ)) atTop (𝓝 mean))
    (level : ℕ) (v : Address d) :
    Tendsto (fun n => inputs active data level v n / (n : ℝ)) atTop (𝓝 mean) ∧
    Equivalent (output (FiniteTraffic.initialAt data.1 level v active) (inputs active data level v))
      (positive (queues active roots level v).departure) ∧
    (∀ᶠ t : ℝ in atTop,
      queueWorkload (inputs active data level v) (FiniteTraffic.initialAt data.1 level v active).clearance t =
        bilateralWorkload (queues active roots level v).arrival.time (queues active roots level v).departure.time t) := by
  induction level generalizing v with
  | zero =>
      refine ⟨hMean v, ?_⟩
      apply BoundaryQueueCoupling.compare (roots v) _ _ mean hLoad
      rw [hExternal v]
      exact equivalent_refl _
      exact hMean v
  | succ level ih =>
      let pred := upstream active level v
      have hPrevious := ih pred
      have hOutputMean := output_average (FiniteTraffic.initialAt data.1 level pred active)
        (inputs active data level pred) mean hLoad hPrevious.1
      have hInputMean : Tendsto (fun n => inputs active data (level + 1) v n / (n : ℝ))
          atTop (𝓝 mean) := FiniteArrivalPrefix.prefix_average _ _ _ mean hOutputMean
      refine ⟨hInputMean, ?_⟩
      apply BoundaryQueueCoupling.compare (queues active roots (level + 1) v) _ _ mean hLoad
      · exact equivalent_trans (FiniteArrivalPrefix.prefix_equivalent _ _ _) hPrevious.2.1
      · exact hInputMean

noncomputable def law {d : ℕ} (rate : ℝ≥0) (active : Bool) (ν : Measure (Configuration d)) :
    Measure (Noise d) := ν.prod (sourceLaw d rate (BoundaryInputs.routingParameter active))

theorem law_probability {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate) (active : Bool)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law rate active ν) := by
  have := sourceLaw_probability d hr (BoundaryInputs.routingParameter active)
  unfold law
  infer_instance

theorem projection_preserving {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate) (active : Bool)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun data : Noise d => configuration data.2) (law rate active ν)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
  have := sourceLaw_probability d hr (BoundaryInputs.routingParameter active)
  have hSource : MeasurePreserving (@configuration d)
      (sourceLaw d rate (BoundaryInputs.routingParameter active))
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) :=
    ⟨measurable_configuration d, sourceLaw_map_configuration d hr _⟩
  exact hSource.comp (measurePreserving_snd (μ := ν))

theorem initial_law {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate) (active : Bool)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (Prod.fst : Noise d → Configuration d) (law rate active ν) ν := by
  have := sourceLaw_probability d hr (BoundaryInputs.routingParameter active)
  exact measurePreserving_fst

theorem ae_matches {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (active : Bool)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    ∀ᵐ data ∂law rate active ν, ∀ᶠ t : ℝ in atTop,
      snapshot active t data = BoundarySnapshot.snapshot active t (configuration data.2) := by
  classical
  have := sourceLaw_probability d hr (BoundaryInputs.routingParameter active)
  have := FirstLevelDepartureStreams.samplingLaw_probability hr (BoundaryInputs.routingParameter active)
  have hFamily : ∀ᵐ sources ∂sourceLaw d rate (BoundaryInputs.routingParameter active),
      ∀ v, BoundarySource.Good rate active (sources v) := by
    rw [ae_all_iff]
    intro v
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address d => FirstLevelDepartureStreams.samplingLaw rate (BoundaryInputs.routingParameter active))
      v).quasiMeasurePreserving.ae (BoundarySource.ae_good hr hRate active)
  have hSample := (measurePreserving_snd (μ := ν)).quasiMeasurePreserving.ae hFamily
  filter_upwards [hSample] with data hg
  choose roots hPos hSep hWork hCounts hMean using
    (fun v => BoundarySource.regular_queue hr active (data.2 v) (hg v))
  have hLoad : 1 < (rate : ℝ)⁻¹ := (one_lt_inv₀ (show 0 < (rate : ℝ) from hr)).mpr hRate
  have hArc (arc : Arc d) : ∀ᶠ t : ℝ in atTop,
      snapshot active t data arc = BoundarySnapshot.snapshot active t (configuration data.2) arc := by
    by_cases hPort : arc.2.2 = active
    · have hCompare := compare_levels active data roots _ hLoad hPos hMean arc.1 arc.2.1
      filter_upwards [hCompare.2.2] with t ht
      have hRef := reference_workload active roots (configuration data.2) hWork hCounts arc.1 arc.2.1 t
      have hInit : FiniteTraffic.initialAt data.1 arc.1 arc.2.1 active = data.1 arc.1 arc.2.1 active := by
        simp only [FiniteTraffic.initialAt, dite_eq_left arc.1.isLt]
      rw [hInit] at ht
      simpa only [snapshot, hPort, ↓reduceIte, BoundarySnapshot.snapshot] using
        congrArg ENNReal.toReal (ht.trans hRef)
    · filter_upwards [inactive_eventually_zero (data.1 arc.1 arc.2.1 arc.2.2)] with t ht
      simp only [snapshot, hPort, ↓reduceIte, ht, ENNReal.toReal_zero,
        BoundarySnapshot.snapshot, events, MarkedWorkload.workload, essSup_measure_zero, bot_eq_zero,
        ENNReal.toReal_zero]
  filter_upwards [Filter.eventually_all.mpr hArc] with t ht
  exact funext ht

theorem reference_identDistrib {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate) (active : Bool)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] (t : ℝ) :
    IdentDistrib (fun data : Noise d => BoundarySnapshot.snapshot active t (configuration data.2))
      (BoundarySnapshot.snapshot active 0) (law rate active ν)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
  have hp := projection_preserving hr active ν
  have hProject : IdentDistrib
      (fun data : Noise d => BoundarySnapshot.snapshot active t (configuration data.2))
      (BoundarySnapshot.snapshot active t) (law rate active ν)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
    refine ⟨((BoundarySnapshot.measurable_snapshot active t).comp hp.measurable).aemeasurable,
      (BoundarySnapshot.measurable_snapshot active t).aemeasurable, ?_⟩
    change (law rate active ν).map (BoundarySnapshot.snapshot active t ∘ (fun data : Noise d => configuration data.2)) = _
    rw [← Measure.map_map (BoundarySnapshot.measurable_snapshot active t) hp.measurable, hp.map_eq]
  exact hProject.trans (BoundarySnapshot.snapshot_identDistrib hr active t)

theorem ae_reference_finite {d : ℕ} {rate : ℝ≥0} (hr : 0 < rate)
    (hRate : (rate : ℝ) < 1) (active : Bool) (t : ℝ) :
    ∀ᵐ cfg ∂StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active),
      ∀ arc : Arc d, MarkedWorkload.workload (events active cfg arc.1 arc.2.1 arc.2.2) t ≠ ⊤ := by
  classical
  have := FirstLevelDepartureStreams.samplingLaw_probability hr (BoundaryInputs.routingParameter active)
  have hFamily : ∀ᵐ sources ∂sourceLaw d rate (BoundaryInputs.routingParameter active),
      ∀ v, BoundarySource.Good rate active (sources v) := by
    rw [ae_all_iff]
    intro v
    exact (measurePreserving_eval_infinitePi
      (fun _ : Address d => FirstLevelDepartureStreams.samplingLaw rate (BoundaryInputs.routingParameter active))
      v).quasiMeasurePreserving.ae (BoundarySource.ae_good hr hRate active)
  rw [← sourceLaw_map_configuration d hr (BoundaryInputs.routingParameter active)]
  have hs : MeasurableSet {cfg : StationaryFirstMerge.Configuration d |
      ∀ arc : Arc d, MarkedWorkload.workload (events active cfg arc.1 arc.2.1 arc.2.2) t ≠ ⊤} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun arc => (measurableSet_eq_fun
      ((MarkedWorkload.measurable_workload t).comp (measurable_events active arc.1 arc.2.1 arc.2.2))
      measurable_const).compl)
  apply (ae_map_iff (measurable_configuration d).aemeasurable hs).mpr
  filter_upwards [hFamily] with sources hg
  choose roots hPos hSep hWork hCounts hMean using
    (fun v => BoundarySource.regular_queue hr active (sources v) (hg v))
  intro arc
  by_cases hPort : arc.2.2 = active
  · rw [hPort, ← reference_workload active roots (configuration sources) hWork hCounts arc.1 arc.2.1 t]
    exact bilateralWorkload_ne_top _ _ (queues active roots arc.1 arc.2.1).departure.ordered t
  · simp only [events, hPort, ↓reduceIte, MarkedWorkload.workload, essSup_measure_zero]
    exact ENNReal.zero_ne_top

/-- Both deterministic-routing endpoints, with arbitrary probability laws on
finite initial states, converge to the same explicitly stationary target. -/
theorem continuous_tendstoInDistribution {d : ℕ} {rate : ℝ≥0}
    (hr : 0 < rate) (hRate : (rate : ℝ) < 1) (active : Bool)
    (ν : Measure (Configuration d)) [IsProbabilityMeasure ν] :
    letI := law_probability hr active ν
    letI := StationaryFirstMerge.law_probability d hr (BoundaryInputs.routingParameter active)
    TendstoInDistribution (fun t : ℝ => snapshot active t) atTop
      (BoundarySnapshot.snapshot active 0) (fun _ => law rate active ν)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
  have := law_probability hr active ν
  have := StationaryFirstMerge.law_probability d hr (BoundaryInputs.routingParameter active)
  refine ⟨fun t => (measurable_snapshot active t).aemeasurable,
    (BoundarySnapshot.measurable_snapshot active 0).aemeasurable, ?_⟩
  apply Filter.tendsto_of_seq_tendsto
  intro time hTime
  let x := fun n => snapshot (d := d) active (time n)
  let y := fun n (data : Noise d) => BoundarySnapshot.snapshot active (time n) (configuration data.2)
  let z := BoundarySnapshot.snapshot (d := d) active 0
  have hIdent : ∀ n, IdentDistrib (y n) z (law rate active ν)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) :=
    fun n => reference_identDistrib hr active ν (time n)
  have hY : TendstoInDistribution y atTop z (fun _ => law rate active ν)
      (StationaryFirstMerge.law d rate (BoundaryInputs.routingParameter active)) := by
    apply tendstoInDistribution_of_identDistrib (0 : ℕ)
    · intro n
      exact (hIdent 0).trans (hIdent n).symm
    · exact hIdent 0
  have hx (n : ℕ) : Measurable (x n) := measurable_snapshot active (time n)
  have hy (n : ℕ) : Measurable (y n) :=
    (BoundarySnapshot.measurable_snapshot active (time n)).comp
      (projection_preserving hr active ν).measurable
  have hDiff : ∀ᵐ data ∂law rate active ν,
      Tendsto (fun n => x n data - y n data) atTop (𝓝 (0 : Arc d → ℝ)) := by
    filter_upwards [ae_matches hr hRate active ν] with data hData
    have hZero : (fun n => x n data - y n data) =ᶠ[atTop] fun _ => (0 : Arc d → ℝ) :=
      (hTime.eventually hData).mono (fun n hn => sub_eq_zero.mpr hn)
    exact tendsto_const_nhds.congr' hZero.symm
  have hMeasure : TendstoInMeasure (law rate active ν) (x - y) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n => ((hx n).sub (hy n)).aestronglyMeasurable) hDiff
  exact (tendstoInDistribution_of_tendstoInMeasure_sub x z hY hMeasure
    (fun n => (hx n).aemeasurable)).tendsto

end ButterflyQueues.BoundaryProtocol
