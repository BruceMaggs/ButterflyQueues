module
public import ButterflyQueues.MeasureCampbell
public import ButterflyQueues.RoutedPoissonSourceLaw
public import ButterflyQueues.SourceIntensity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ButterflyQueues.PacketFlowBalance
open MarkedCampbell MeasureCampbell
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Moving every packet from its arrival epoch to its actual departure
epoch leaves the stationary first-moment time measure unchanged. -/
theorem departure_intensity_eq (process : Process Ω μ) :
    process.intensity.map departureEpoch = process.intensity.map Prod.fst := by
  let : IsFiniteMeasureOnCompacts (process.intensity.map Prod.fst) := process.finite_time_intensity
  have hShift := StationaryMarkedTransport.map_rebase process.intensity process.intensity_stationary
    (fun duration : NNReal => (duration : ℝ)) measurable_coe_nnreal_real
  have hMap := congrArg (fun M : Measure LittleLaw.PacketMark => M.map Prod.fst) hShift
  rw [Measure.map_map measurable_fst
    (StationaryMarkedTransport.measurable_rebase _ measurable_coe_nnreal_real)] at hMap
  exact hMap

theorem expected_departures_eq_arrivals (process : Process Ω μ) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ sample, (process.events sample).map departureEpoch s ∂μ) =
      ∫⁻ sample, (process.events sample).map Prod.fst s ∂μ := by
  have hLeft : (process.intensity.map departureEpoch) s =
      ∫⁻ sample, (process.events sample).map departureEpoch s ∂μ := by
    rw [Process.intensity, Measure.map_bind process.measurable_events.aemeasurable
      measurable_departureEpoch.aemeasurable]
    exact Measure.bind_apply hs
      ((Measure.measurable_map _ measurable_departureEpoch).comp process.measurable_events).aemeasurable
  have hRight : (process.intensity.map Prod.fst) s =
      ∫⁻ sample, (process.events sample).map Prod.fst s ∂μ := by
    rw [Process.intensity, Measure.map_bind process.measurable_events.aemeasurable
      measurable_fst.aemeasurable]
    exact Measure.bind_apply hs
      ((Measure.measurable_map _ measurable_fst).comp process.measurable_events).aemeasurable
  rw [← hLeft, ← hRight, departure_intensity_eq]

/-- Departure intensity equals arrival intensity for every concrete native
FIFO queue. This follows from actual packet displacement and stationarity. -/
theorem native_flow_balance (k : ℕ) {rate : NNReal} {p : unitInterval}
    (hr : 0 < rate) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (hLoad : (rate : ℝ) * max (p : ℝ) (1 - (p : ℝ)) < 1)
    (j : Fin (k + 1)) (v : Butterfly.Address (k + 1)) (port : Bool) :
    (MeasureCampbell.native k hr hp hp' hLoad j v port).intensity.map departureEpoch =
      (MeasureCampbell.native k hr hp hp' hLoad j v port).intensity.map Prod.fst :=
  departure_intensity_eq _

theorem routing_indicator_mean {ι : Type*} (p : unitInterval) (v : ι) (i : ℤ) (port : Bool) :
    (∫⁻ marks : ι → ℤ → Bool, if marks v i = port then (1 : ENNReal) else 0
      ∂QueueInput.routingInputLaw ι p) = ENNReal.ofReal (QueueInput.portProbability p port) := by
  have hEval : MeasurePreserving (fun marks : ι → ℤ → Bool => marks v i)
      (QueueInput.routingInputLaw ι p) (bernoulliMeasure true false p) :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => bernoulliMeasure true false p) i).comp
      (measurePreserving_eval_infinitePi (fun _ : ι => QueueInput.inputLaw (bernoulliMeasure true false p)) v)
  have hMeas : Measurable (fun mark : Bool => if mark = port then (1 : ENNReal) else 0) := measurable_of_countable _
  rw [hEval.lintegral_comp hMeas]
  have hi := ofReal_integral_eq_lintegral_ofReal (integrable_bernoulliMeasure true false p (QueueInput.routedWork port))
    (Eventually.of_forall (fun mark => by dsimp [QueueInput.routedWork]; split_ifs <;> norm_num))
  rw [QueueInput.integral_routedWork] at hi
  simpa only [QueueInput.routedWork, apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero] using hi.symm

/-- Fresh local-arrival-index routing splits first-moment arrival counts
for arbitrary upstream streams. No upstream Poisson or independence-between-
arrivals hypothesis is used. -/
theorem thinning_mean {ι : Type*} [SFinite μ] (p : unitInterval) (v : ι) (port : Bool)
    (a : Ω → ℤ → ℝ) (ha : ∀ i, Measurable (fun sample => a sample i))
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ pair : Ω × (ι → ℤ → Bool), ∑' i : ℤ,
      if pair.2 v i = port ∧ a pair.1 i ∈ s then (1 : ENNReal) else 0
      ∂μ.prod (QueueInput.routingInputLaw ι p)) =
      ENNReal.ofReal (QueueInput.portProbability p port) *
        ∫⁻ sample, ∑' i : ℤ, if a sample i ∈ s then (1 : ENNReal) else 0 ∂μ := by
  have hTerm (i : ℤ) : Measurable (fun pair : Ω × (ι → ℤ → Bool) =>
      if pair.2 v i = port ∧ a pair.1 i ∈ s then (1 : ENNReal) else 0) :=
    Measurable.ite
      (((measurableSet_singleton port).preimage
        ((measurable_pi_apply i).comp ((measurable_pi_apply v).comp measurable_snd))).inter
        (hs.preimage ((ha i).comp measurable_fst))) measurable_const measurable_const
  rw [lintegral_prod _ (Measurable.tsum hTerm).aemeasurable]
  calc
    _ = ∫⁻ sample, ∑' i : ℤ, if a sample i ∈ s then
        ENNReal.ofReal (QueueInput.portProbability p port) else 0 ∂μ := by
      apply lintegral_congr
      intro sample
      rw [lintegral_tsum]
      · apply tsum_congr
        intro i
        by_cases h : a sample i ∈ s
        · simpa only [h, and_true, ite_true] using routing_indicator_mean p v i port
        · simp [h]
      · intro i
        exact ((hTerm i).comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ sample, ENNReal.ofReal (QueueInput.portProbability p port) *
        ∑' i : ℤ, if a sample i ∈ s then (1 : ENNReal) else 0 ∂μ := by
      apply lintegral_congr
      intro sample
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro i
      split_ifs <;> simp
    _ = _ := lintegral_const_mul _ (Measurable.tsum (fun i =>
      Measurable.ite (hs.preimage (ha i)) measurable_const measurable_const))
/-- Exact first-level FIFO arrival intensity from the already identified
original locally routed Poisson sources. -/
theorem first_arrival_mean {rate : NNReal} {p : unitInterval} (hr : 0 < rate)
    (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) (port : Bool) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ cfg : StationaryFirstLevel.Snapshot, (cfg port).map Prod.fst s ∂StationaryFirstLevel.law rate p) =
      (RoutedPoissonSourceLaw.portRate rate p port : ENNReal) * volume s := by
  have hm : Measurable (fun cfg : StationaryFirstLevel.Snapshot => (cfg port).map Prod.fst s) :=
    ((Measure.measurable_coe hs).comp (Measure.measurable_map _ measurable_fst)).comp (measurable_pi_apply port)
  rw [← FirstLevelDepartureStreams.samplingLaw_map_state hr p, lintegral_map hm StationaryFirstLevel.measurable_state]
  change (∫⁻ pair, RoutedPoissonWindows.input port pair s ∂FirstLevelDepartureStreams.samplingLaw rate p) = _
  rw [(RoutedPoissonSourceLaw.input_preserving hr p port).lintegral_comp (Measure.measurable_coe hs)]
  apply SourceIntensity.expected_count _ s hs
  apply NNReal.coe_pos.mp
  rw [RoutedPoissonSourceLaw.portRate, PoissonColourCounts.routing_rate]
  exact mul_pos hr (FirstLevelDepartureStreams.port_positive p hp hp' port)

variable {d : ℕ}

theorem downstream_arrival_count (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d)
    (pair : StationaryButterflyStep.Sample d Ω) (v : Butterfly.Address d) (port : Bool)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (StationaryButterflyStep.snapshot input stage pair v port).map Prod.fst s =
      ∑' i : ℤ, if pair.2 v i = port ∧ (StationaryButterflyStep.merged input stage pair.1 v).time i ∈ s
        then (1 : ENNReal) else 0 := by
  unfold StationaryButterflyStep.snapshot MarkedCampbell.countingMeasure
  rw [Measure.map_sum measurable_fst.aemeasurable, Measure.sum_apply _ hs]
  apply tsum_congr
  intro i
  by_cases hMark : pair.2 v i = port
  · simp [StationaryButterflyStep.packets, hMark, MarkedCampbell.eventMeasure,
      Measure.map_dirac' measurable_fst, Measure.dirac_apply' _ hs]
    rw [Set.indicator_apply]
    rfl
  · simp [StationaryButterflyStep.packets, hMark, MarkedCampbell.eventMeasure]

theorem downstream_arrival_mean [SFinite μ] (input : StationaryButterflyStep.Input d Ω μ)
    (stage : Fin d) (p : unitInterval) (v : Butterfly.Address d) (port : Bool)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ pair, (StationaryButterflyStep.snapshot input stage pair v port).map Prod.fst s
      ∂StationaryButterflyStep.sampleLaw p μ) =
      ENNReal.ofReal (QueueInput.portProbability p port) *
        ∫⁻ sample, TwoSidedMerge.countingMeasure (StationaryButterflyStep.merged input stage sample v) s ∂μ := by
  simp_rw [downstream_arrival_count input stage _ v port s hs]
  have h := thinning_mean (μ := μ) p v port (fun sample => (StationaryButterflyStep.merged input stage sample v).time)
    (StationaryButterflyStep.measurable_merged input stage v) s hs
  have hCount (sample : Ω) : TwoSidedMerge.countingMeasure (StationaryButterflyStep.merged input stage sample v) s =
      ∑' i : ℤ, if (StationaryButterflyStep.merged input stage sample v).time i ∈ s then (1 : ENNReal) else 0 := by
    rw [TwoSidedMerge.countingMeasure, Measure.sum_apply _ hs]
    apply tsum_congr
    intro i
    rw [Measure.dirac_apply' _ hs, Set.indicator_apply]
    rfl
  simp_rw [hCount]
  exact h
/-- Passing to the full-measure regular-path space leaves the original
independent local-arrival-index routing expectation unchanged. -/
theorem good_downstream_arrival_mean [IsProbabilityMeasure μ]
    (input : StationaryButterflyStep.Input d Ω μ) (stage : Fin d) (p : unitInterval)
    (hFull : ∀ᵐ pair ∂StationaryButterflyStep.sampleLaw p μ, StationaryButterflyStep.Good input stage pair)
    (v : Butterfly.Address d) (port : Bool) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫⁻ pair : StationaryButterflyStep.GoodSample input stage,
      (StationaryButterflyStep.snapshot input stage pair.val v port).map Prod.fst s
      ∂StationaryButterflyStep.goodLaw input stage p) =
      ENNReal.ofReal (QueueInput.portProbability p port) *
        ∫⁻ sample, TwoSidedMerge.countingMeasure (StationaryButterflyStep.merged input stage sample v) s ∂μ := by
  have hm : Measurable (fun pair => (StationaryButterflyStep.snapshot input stage pair v port).map Prod.fst s) :=
    (Measure.measurable_coe hs).comp ((Measure.measurable_map _ measurable_fst).comp
      ((measurable_pi_apply port).comp ((measurable_pi_apply v).comp
        (StationaryButterflyStep.measurable_snapshot input stage))))
  calc
    _ = ∫⁻ pair, (StationaryButterflyStep.snapshot input stage pair v port).map Prod.fst s
        ∂StationaryButterflyStep.sampleLaw p μ :=
      (FullMeasureSubtype.inclusion_preserving (StationaryButterflyStep.measurableSet_good input stage) hFull).lintegral_comp hm
    _ = _ := downstream_arrival_mean input stage p v port s hs
end ButterflyQueues.PacketFlowBalance